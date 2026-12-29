(* ===================================================================== *)
(* FILE          : Term.sml                                              *)
(* DESCRIPTION   : ML-style typed lambda terms (no ML "let" though).     *)
(*                                                                       *)
(* AUTHOR        : (c) Konrad Slind, University of Calgary               *)
(* DATE          : August 26, 1991                                       *)
(* Modified      : September 22, 1997, Ken Larsen (functor removal)      *)
(* Rewritten     : 1999, Bruno Barras, to use explicit substitutions     *)
(* Modified      : July 2000, Konrad Slind, for Moscow ML 2.00           *)
(* ===================================================================== *)

structure Term :> Term =
struct

open Feedback Lib Subst Type_dtype KernelTypes

val kernelid = "stdknl"

type 'a set = 'a HOLset.set;

val ERR = mk_HOL_ERR "Term";
val WARN = HOL_WARNING "Term";

val --> = Type.-->;   infixr 3 -->;

infix |-> ##;

(*---------------------------------------------------------------------------
               Create the signature for HOL terms
 ---------------------------------------------------------------------------*)

fun termsig() = Context.termsig (Context.live())
fun upd_termsig f = Context.update (Context.map_termsig f)
fun genupd_termsig f =
    Context.gen_update (fn c =>
      let val (new, r) = f (Context.termsig c)
      in (Context.map_termsig (fn _ => new) c, r) end)

fun term_epoch () = KernelSig.symtab_epoch (termsig())
fun display_name_of_id id = KernelSig.display_name_of_id (termsig()) id

fun prim_delete_const (kn as {Thy, Name}) =
    if KernelSig.is_sealed_thy Thy then
      raise ERR "prim_delete_const"
            ("target theory \"" ^ Thy ^
             "\" is sealed; cross-theory deletes are refused")
    else
      upd_termsig (#1 o KernelSig.retire_name kn)
fun prim_new_const (k as {Thy,Name}) ty = let
  val _ = not (KernelSig.is_sealed_thy Thy) orelse
          raise ERR "prim_new_const"
                ("target theory \"" ^ Thy ^
                 "\" is sealed; cross-theory mints are refused")
  val hty = if Type.polymorphic ty then POLY ty else GRND ty
  val id = genupd_termsig (KernelSig.insert(k, hty))
in
  Const(id, hty)
end

fun prim_load_const (k as {Thy,Name}) ty = let
  val hty = if Type.polymorphic ty then POLY ty else GRND ty
in
  KernelSig.epoch_of (genupd_termsig (KernelSig.insert_sealed_const (k, hty))) =
  KernelSig.canonical_const_epoch
end
fun del_segment s =
    if KernelSig.is_sealed_thy s then
      raise ERR "del_segment"
            ("theory \"" ^ s ^ "\" is sealed; segment delete refused")
    else
      upd_termsig (KernelSig.del_segment s)

(*---------------------------------------------------------------------------*
 * Builtin constants. These are in every HOL signature, and it is            *
 * convenient to nail them down here.                                        *
 *---------------------------------------------------------------------------*)

local
  open KernelSig Type
  val eq_ty = POLY (alpha --> alpha --> bool)
  val hil_ty = POLY ((alpha --> bool) --> alpha)
  val imp_ty = GRND (bool --> bool --> bool)
in
  val eq_id = genupd_termsig (insert({Name = "=", Thy = "min"}, eq_ty))
  val hil_id = genupd_termsig(insert({Name = "@", Thy = "min"}, hil_ty))
  val imp_id = genupd_termsig(insert({Name = "==>", Thy = "min"}, imp_ty))

  val eqc = Const (eq_id,eq_ty)
  val equality = eqc
  val hil = Const (hil_id,hil_ty)
  val imp = Const (imp_id,imp_ty)
end

(* Seal "min" once its builtin types (fun, bool, ind) and constants
   (=, @, ==>) are in place: nothing legitimate mints or retires
   min-owned entries after this point. *)
val _ = KernelSig.mark_sealed_thy "min"

(*---------------------------------------------------------------------------*
    Useful functions to hide explicit substitutions
    Important invariant: never delay subst on atoms, and compose Clos.
    Therefore, in Clos{Env,Body}, Body is either a Comb or an Abs.
    This invariant is enforced if we always use mk_clos instead of Clos.
 ---------------------------------------------------------------------------*)

fun mk_clos (s, Bv i) =
      (case (Subst.exp_rel(s,i))
        of (0, SOME t) => t
         | (k, SOME t) => mk_clos (Subst.shift(k,Subst.id), t)
         | (v, NONE)   => Bv v)
  | mk_clos (s, t as Fv _)     = t
  | mk_clos (s, t as Const _)  = t
  | mk_clos (s,Clos(Env,Body)) = Clos(Subst.comp mk_clos (s,Env), Body)
  | mk_clos (s,t)              = Clos(s, t)
;

(*---------------------------------------------------------------------------
    Propagate substitutions so that we are sure the head of the term is
    not a delayed substitution.
 ---------------------------------------------------------------------------*)

fun push_clos (Clos(E, Comb(f,x))) = Comb(mk_clos(E,f), mk_clos(E,x))
  | push_clos (Clos(E, Abs(v,M)))  = Abs(v, mk_clos (Subst.lift(1,E),M))
  | push_clos _ = raise ERR "push_clos" "not a subst"
;

(*---------------------------------------------------------------------------*
 * Computing the type of a term.                                             *
 *---------------------------------------------------------------------------*)

local fun lookup 0 (ty::_)  = ty
        | lookup n (_::rst) = lookup (n-1) rst
        | lookup _ []       = raise ERR "type_of" "lookup"
      fun ty_of (Fv(_,Ty)) _           = Ty
        | ty_of (Const(_,GRND Ty)) _   = Ty
        | ty_of (Const(_,POLY Ty)) _   = Ty
        | ty_of (Bv i) E               = lookup i E
        | ty_of (Comb(Rator, _)) E     = snd(Type.dom_rng(ty_of Rator E))
        | ty_of (t as Clos _) E        = ty_of (push_clos t) E
        | ty_of (Abs(Fv(_,Ty),Body)) E = Ty --> ty_of Body (Ty::E)
        | ty_of _ _ = raise ERR "type_of" "term construction"
in
fun type_of tm = ty_of tm []
end;


(*---------------------------------------------------------------------------
                Discriminators
 ---------------------------------------------------------------------------*)

fun is_bvar (Bv _)    = true | is_bvar _  = false;
fun is_var  (Fv _)    = true | is_var _   = false;
fun is_const(Const _) = true | is_const _ = false;
fun is_comb(Comb _) = true | is_comb(Clos(_,Comb _)) = true | is_comb _ = false
fun is_abs(Abs _) = true | is_abs(Clos(_,Abs _)) = true | is_abs _ = false;


(*---------------------------------------------------------------------------*
 * The type variables of a lambda term.                                      *
 *---------------------------------------------------------------------------*)

local fun tyV (Fv(_,Ty)) A         = Type.type_vars_acc Ty A
        | tyV (Bv _) A             = A
        | tyV (Const(_,GRND _)) A  = A
        | tyV (Const(_,POLY Ty)) A = Type.type_vars_acc Ty A
        | tyV (Comb(Rator,Rand)) A = tyV Rand (tyV Rator A)
        | tyV (Abs(Bvar,Body)) A   = tyV Body (tyV Bvar A)
        | tyV (t as Clos _) A      = tyV (push_clos t) A
in
fun type_vars_in_term tm = tyV tm []
end;

(*---------------------------------------------------------------------------*
 * The free variables of a lambda term. Tail recursive (from Ken Larsen).    *
 *---------------------------------------------------------------------------*)

local fun FV ((v as Fv _)::t) A = FV t (Lib.insert v A)
        | FV ((Comb(f,x))::t) A = FV (f::x::t) A
        | FV ((Abs(_,Body))::t) A = FV (Body::t) A
        | FV ((M as Clos _)::t) A = FV (push_clos M::t) A
        | FV (_::t) A = FV t A
        | FV [] A = A
in
fun free_vars tm = FV [tm] []
end;

(*---------------------------------------------------------------------------*
 * The free variables of a lambda term, in textual order.                    *
 *---------------------------------------------------------------------------*)

fun free_vars_lr tm =
  let fun FV ((v as Fv _)::t) A   = FV t (Lib.insert v A)
        | FV (Bv _::t) A          = FV t A
        | FV (Const _::t) A       = FV t A
        | FV (Comb(M,N)::t) A     = FV (M::N::t) A
        | FV (Abs(_,M)::t) A      = FV (M::t) A
        | FV ((M as Clos _)::t) A = FV (push_clos M::t) A
        | FV [] A = rev A
  in
     FV [tm] []
  end;

(*---------------------------------------------------------------------------*
 * The set of all variables in a term, represented as a list.                *
 *---------------------------------------------------------------------------*)

local fun vars (v as Fv _) A        = Lib.insert v A
        | vars (Comb(Rator,Rand)) A = vars Rand (vars Rator A)
        | vars (Abs(Bvar,Body)) A   = vars Body (vars Bvar A)
        | vars (t as Clos _) A      = vars (push_clos t) A
        | vars _ A = A
in
fun all_vars tm = vars tm []
end;

fun free_varsl tm_list = itlist (union o free_vars) tm_list []
fun all_varsl tm_list  = itlist (union o all_vars) tm_list [];

(*---------------------------------------------------------------------------
     Support for efficient sets of variables
 ---------------------------------------------------------------------------*)

fun var_compare (Fv(s1,ty1), Fv(s2,ty2)) =
       (case String.compare (s1,s2)
         of EQUAL => Type.compare (ty1,ty2)
          | x => x)
  | var_compare _ = raise ERR "var_compare" "variables required";

val empty_varset = HOLset.empty var_compare

(* ----------------------------------------------------------------------
    A total ordering on terms that respects alpha equivalence.
    Fv < Bv < Const < Comb < Abs
   ---------------------------------------------------------------------- *)

fun fast_term_eq (t1:term) (t2:term) = Portable.pointer_eq (t1,t2)

fun compare (t1,t2) =
    if fast_term_eq t1 t2 then EQUAL else
    case (t1,t2) of
      (t1 as Clos _, t2)     => compare (push_clos t1, t2)
    | (t1, t2 as Clos _)     => compare (t1, push_clos t2)
    | (u as Fv _, v as Fv _) => var_compare (u,v)
    | (Fv _, _)              => LESS
    | (Bv _, Fv _)           => GREATER
    | (Bv i, Bv j)           => Int.compare (i,j)
    | (Bv _, _)              => LESS
    | (Const _, Fv _)        => GREATER
    | (Const _, Bv _)        => GREATER
    | (Const(c1,ty1),
       Const(c2,ty2))        => (case KernelSig.id_compare (c1, c2)
                                  of EQUAL => Type.compare (to_hol_type ty1,
                                                            to_hol_type ty2)
                                   | x => x)
    | (Const _, _)           => LESS
    | (Comb(M,N),Comb(P,Q))  => (case compare (M,P)
                                  of EQUAL => compare (N,Q)
                                   | x => x)
    | (Comb _, Abs _)        => LESS
    | (Comb _, _)            => GREATER
    | (Abs(Fv(_, ty1),M),
       Abs(Fv(_, ty2),N))    => (case Type.compare(ty1,ty2)
                                  of EQUAL => compare (M,N)
                                   | x => x)
    | (Abs _, _)             => GREATER;

val empty_tmset = HOLset.empty compare
fun term_eq t1 t2 = compare(t1,t2) = EQUAL

(* ----------------------------------------------------------------------
    All "atoms" (variables (bound or free) and constants).

    Does not respect alpha-equivalence
   ---------------------------------------------------------------------- *)

fun all_atomsl tlist A =
    case tlist of
        [] => A
      | t::ts =>
        let
        in
          case t of
              Fv _ => all_atomsl ts (HOLset.add(A,t))
            | Const _ => all_atomsl ts (HOLset.add(A,t))
            | Comb(Rator,Rand) => all_atomsl (Rator::Rand::ts) A
            | Abs(v,body) => all_atomsl (body::ts) (HOLset.add(A,v))
            | Clos _ => all_atomsl (push_clos t::ts) A
            | Bv _ => all_atomsl ts A
        end

fun all_atoms t = all_atomsl [t] empty_tmset

(*---------------------------------------------------------------------------
        Free variables of a term. Tail recursive. Returns a set.
 ---------------------------------------------------------------------------*)

fun FVL [] A = A
  | FVL ((v as Fv _)::rst) A      = FVL rst (HOLset.add(A,v))
  | FVL (Comb(Rator,Rand)::rst) A = FVL (Rator::Rand::rst) A
  | FVL (Abs(_,Body)::rst) A      = FVL (Body::rst) A
  | FVL ((t as Clos _)::rst) A    = FVL (push_clos t::rst) A
  | FVL (_::rst) A                = FVL rst A


(* ----------------------------------------------------------------------
    free_in tm M : does tm occur free in M?
   ---------------------------------------------------------------------- *)

fun free_in tm =
   let fun f1 (Comb(Rator,Rand)) = (f2 Rator) orelse (f2 Rand)
         | f1 (Abs(_,Body)) = f2 Body
         | f1 (t as Clos _) = f2 (push_clos t)
         | f1 _ = false
       and f2 t = term_eq t tm orelse f1 t
   in f2
   end;

(*---------------------------------------------------------------------------
     The following are used in Thm to check side conditions (e.g.,
     does variable v occur free in the assumptions).
 ---------------------------------------------------------------------------*)

fun var_occurs M =
  let val v = (case M of Fv v => v | _ => raise ERR "" "")
      fun occ (Fv u)             = (v=u)
        | occ (Bv _)             = false
        | occ (Const _)          = false
        | occ (Comb(Rator,Rand)) = occ Rand orelse occ Rator
        | occ (Abs(_,Body))      = occ Body
        | occ (t as Clos _)      = occ (push_clos t)
   in occ end
   handle HOL_ERR _ => raise ERR "var_occurs" "not a variable";


(*---------------------------------------------------------------------------*
 * Making variables                                                          *
 *---------------------------------------------------------------------------*)

val mk_var = Fv

fun inST s = KernelSig.nameExists (termsig()) s

(*---------------------------------------------------------------------------*
 *   "genvars" are a Lisp-style "gensym" for HOL variables.                  *
 *---------------------------------------------------------------------------*)

local val genvar_prefix = "%%genvar%%"
      fun num2name i = genvar_prefix^Int.toString i
      val num_stream = Portable.make_counter{init=0,inc=1}
in
fun genvar ty = Fv(num2name(num_stream()), ty)

fun genvars ty =
 let fun gen acc n = if n <= 0 then rev acc else gen (genvar ty::acc) (n-1)
 in gen []
 end

fun is_genvar (Fv(Name,_)) = String.isPrefix genvar_prefix Name
  | is_genvar _ = false;
end;


(*---------------------------------------------------------------------------*
 * Given a variable and a list of variables, if the variable does not exist  *
 * on the list, then return the variable. Otherwise, rename the variable and *
 * try again. Note well that the variant uses only the name of the variable  *
 * as a basis for testing equality. Experience has shown that basing the     *
 * comparison on both the name and the type of the variable resulted in      *
 * needlessly confusing formulas occasionally being displayed in interactive *
 * sessions.                                                                 *
 *---------------------------------------------------------------------------*)


fun gen_variant P caller =
  let fun var_name _ (Fv(Name,_)) = Name
        | var_name caller _ = raise ERR caller "not a variable"
      fun vary vlist (Fv(Name,Ty)) =
          let val L = map (var_name caller) vlist
              fun loop s =
                  if mem s L orelse P s then loop (s ^ "'")
                  else s
          in mk_var(loop Name, Ty)
          end
        | vary _ _ = raise ERR caller "2nd argument should be a variable"
  in vary
  end;

val variant      = gen_variant inST "variant"
val prim_variant = gen_variant (K false) "prim_variant";

fun numvariant avoids (Fv(Name,Ty)) =
    let
      fun var_name (Fv(Name,_)) = Name
        | var_name _ =
             raise ERR "numvariant" "Avoids list contains non-variable"
      val nms = map var_name avoids
      fun vary s = let val s' = Lexis.tmvar_vary s
                   in
                     if inST s' then vary s' else s'
                   end
    in
      Fv(Lexis.gen_variant vary nms Name, Ty)
    end
  | numvariant _ _ =
      raise ERR "numvariant" "2nd argument should be a variable"

fun mk_primed_var (Name,Ty) =
    gen_variant inST "mk_primed_var" [] (Fv(Name,Ty))

(*---------------------------------------------------------------------------*
 *             Making constants.                                             *
 *                                                                           *
 * We grab the constant scheme from the signature. If it is ground, then     *
 * we just return the scheme. Thus there will only be one copy of any        *
 * ground constant. If it is polymorphic, we match its type against the      *
 * given type. If the match is the identity substitution, we just return     *
 * the constant. If the match moves some variables, then we check that the   *
 * instance is ground (and then return GRND); otherwise the type is still    *
 * polymorphic.                                                              *
 *---------------------------------------------------------------------------*)

fun decls nm =
    let
      fun f ({Name,...}, info as (_, ty), A) =
          if nm = Name andalso Type.uptodate_type (to_hol_type ty) then
            Const info :: A
          else A
    in
      KernelSig.foldl f [] (termsig())
    end

fun prim_mk_const (knm as {Name,Thy}) =
 case KernelSig.peek(termsig(), knm) of
     KernelSig.Success c => Const c
   | KernelSig.Failure (KernelSig.NoSuchThy _) =>
     raise ERR "prim_mk_const"
           ("Theory segment "^Lib.quote Thy^" not in ancestry")
   | _ =>
     raise ERR "prim_mk_const"
               (Lib.quote Name^" not found in theory "^Lib.quote Thy)

fun ground x = Lib.all (fn {redex,residue} => not(Type.polymorphic residue)) x;

fun create_const errstr (const as (_,GRND pat)) Ty =
      if Ty=pat then Const const
      else raise ERR "create_const" "not a type match"
  | create_const errstr (const as (r,POLY pat)) Ty =
     ((case Type.raw_match_type pat Ty ([],[])
        of ([],_) => Const const
         | (S,[]) => Const(r, if ground S then GRND Ty else POLY Ty)
         | (S, _) => Const(r,POLY Ty))
        handle HOL_ERR _ => raise ERR errstr
             (String.concat["Not a type instance: ", KernelSig.id_toString r]))


fun mk_thy_const {Thy,Name,Ty} = let
  val knm = {Thy=Thy,Name=Name}
  open KernelSig
in
  case peek(termsig(), knm) of
      Failure(NoSuchThy _) =>raise ERR "mk_thy_const" ("No such theory: " ^ Thy)
    | Success c => create_const "mk_thy_const" c Ty
    | _ => raise ERR "mk_thy_const" (KernelSig.name_toString knm^" not found")
end

fun first_decl fname Name =
  case KernelSig.listName (termsig()) Name
   of []             => raise ERR fname (Name^" not found")
    | [(_, const)]  => const
    | (_, const) :: _ =>
        (WARN fname (Lib.quote Name^": more than one possibility");
         const)

val current_const = first_decl "current_const";
fun mk_const(Name,Ty) = create_const"mk_const" (first_decl"mk_const" Name) Ty;

fun all_consts() =
    let
      fun buildAll (_, cinfo as (_,v), A) =
          if Type.uptodate_type (to_hol_type v) then Const cinfo :: A else A
    in
      KernelSig.foldl buildAll [] (termsig())
    end
fun thy_consts s =
    let
      fun buildthy ({Thy,...}, cinfo as (_, v), A) =
          if Thy = s andalso Type.uptodate_type (to_hol_type v) then
            Const cinfo :: A
          else A
    in
      KernelSig.foldl buildthy [] (termsig())
    end

fun same_const (Const(id1,_)) (Const(id2,_)) = id1 = id2
  | same_const _ _ = false

(*---------------------------------------------------------------------------*
 *        Making applications                                                *
 *---------------------------------------------------------------------------*)

local val INCOMPAT_TYPES  = Lib.C ERR "incompatible types"
      fun lmk_comb err =
        let fun loop (A,_) [] = A
              | loop (A,typ) (tm::rst) =
                 let val (ty1,ty2) = with_exn Type.dom_rng typ err
                 in if type_of tm = ty1
                    then loop(Comb(A,tm),ty2) rst
                    else raise err
                 end
        in fn (f,L) => loop(f, type_of f) L
        end
      val mk_comb0 = lmk_comb (INCOMPAT_TYPES "mk_comb")
in

fun mk_comb(r as (Abs(Fv(_,Ty),_), Rand)) =
      if type_of Rand = Ty then Comb r else raise INCOMPAT_TYPES "mk_comb"
  | mk_comb(r as (Clos(_,Abs(Fv(_,Ty),_)), Rand)) =
      if type_of Rand = Ty then Comb r else raise INCOMPAT_TYPES "mk_comb"
  | mk_comb(Rator,Rand) = mk_comb0 (Rator,[Rand])

val list_mk_comb = lmk_comb (INCOMPAT_TYPES "list_mk_comb")
end;


fun dest_var (Fv v) = v
  | dest_var _ = raise ERR "dest_var" "not a var"


(*---------------------------------------------------------------------------*
 *                  Alpha conversion                                         *
 *---------------------------------------------------------------------------*)

fun rename_bvar s t =
    case t of
      Abs(Fv(_, Ty), Body) => Abs(Fv(s,Ty), Body)
    | Clos(_, Abs _) => rename_bvar s (push_clos t)
    | _ => raise ERR "rename_bvar" "not an abstraction";


local
  fun EQ(t1,t2) = fast_term_eq t1 t2
  fun subsEQ(s1,s2) = s1 = s2
in
fun aconv t1 t2 = EQ(t1,t2) orelse
 case(t1,t2)
  of (Comb(M,N),Comb(P,Q)) => aconv N Q andalso aconv M P
   | (Abs(Fv(_,ty1),M),
      Abs(Fv(_,ty2),N)) => ty1=ty2 andalso aconv M N
   | (Clos(e1,b1),
      Clos(e2,b2)) => (subsEQ(e1,e2) andalso EQ(b1,b2))
                       orelse aconv (push_clos t1) (push_clos t2)
   | (Clos _, _) => aconv (push_clos t1) t2
   | (_, Clos _) => aconv t1 (push_clos t2)
   | (M,N)       => (M=N)
end;


(*---------------------------------------------------------------------------*
 *        Beta-reduction. Non-renaming.                                      *
 *---------------------------------------------------------------------------*)

fun beta_conv (Comb(Abs(_,Body), Bv 0)) = Body
  | beta_conv (Comb(Abs(_,Body), Rand)) =
     let fun subs((tm as Bv j),i)     = if i=j then Rand else tm
           | subs(Comb(Rator,Rand),i) = Comb(subs(Rator,i),subs(Rand,i))
           | subs(Abs(v,Body),i)      = Abs(v,subs(Body,i+1))
           | subs (tm as Clos _,i)    = subs(push_clos tm,i)
           | subs (tm,_) = tm
     in
       subs (Body,0)
     end
  | beta_conv (Comb(x as Clos _, Rand)) = beta_conv (Comb(push_clos x, Rand))
  | beta_conv (x as Clos _) = beta_conv (push_clos x)
  | beta_conv _ = raise ERR "beta_conv" "not a beta-redex";


(*---------------------------------------------------------------------------*
 *   Beta-reduction without propagation of the explicit substitution         *
 *   until the next abstraction.                                             *
 *---------------------------------------------------------------------------*)

fun lazy_beta_conv (Comb(Abs(_,Body),Rand)) =
      mk_clos(Subst.cons(Subst.id,Rand), Body)
  | lazy_beta_conv (Comb(Clos(Env, Abs(_,Body)),Rand)) =
      mk_clos(Subst.cons(Env,Rand), Body)
  | lazy_beta_conv (t as Clos _) = lazy_beta_conv (push_clos t)
  | lazy_beta_conv _ = raise ERR "lazy_beta_conv" "not a beta-redex";


(*---------------------------------------------------------------------------*
 *       Eta-conversion                                                      *
 *---------------------------------------------------------------------------*)

local fun pop (tm as Bv i, k) =
           if i=k then raise ERR "eta_conv" "not an eta-redex" else tm
        | pop (Comb(Rator,Rand),k) = Comb(pop(Rator,k), pop(Rand,k))
        | pop (Abs(v,Body), k)     = Abs(v,pop(Body, k+1))
        | pop (tm as Clos _, k)    = pop (push_clos tm, k)
        | pop (tm,k) = tm
      fun eta_body (Comb(Rator,Bv 0)) = pop (Rator,0)
        | eta_body (tm as Clos _)     = eta_body (push_clos tm)
        | eta_body _ = raise ERR "eta_conv" "not an eta-redex"
in
fun eta_conv (Abs(_,Body)) = eta_body Body
  | eta_conv (tm as Clos _)  = eta_conv (push_clos tm)
  | eta_conv _ = raise ERR "eta_conv" "not an eta-redex"
end;


(*---------------------------------------------------------------------------*
 *    Replace arbitrary subterms in a term. Non-renaming.                    *
 *---------------------------------------------------------------------------*)

val emptysubst:(term,term)Binarymap.dict = Binarymap.mkDict compare
local
  open Binarymap
  fun addb [] A = A
    | addb ({redex,residue}::t) (A,b) =
      addb t (if type_of redex = type_of residue
              then (insert(A,redex,residue), is_var redex andalso b)
              else raise ERR "subst" "redex has different type than residue")
  (* a duplicated redex makes the map smaller than the theta-list; only
     then is it worth a second pass to say which redex it was. *)
  fun dup_redex theta =
      let fun recurse seen [] = NONE
            | recurse seen ({redex,residue=_}::t) =
                if HOLset.member(seen, redex) then SOME redex
                else recurse (HOLset.add(seen, redex)) t
      in recurse empty_tmset theta
      end
  fun dupERR theta =
      ERR "subst"
          (case dup_redex theta of
               SOME (Fv(n,_)) => "redex "^Lib.quote n^" occurs twice in subst"
             | _ => "redex occurs twice in subst")
in
fun subst [] = I
  | subst theta =
    let val (fmap,b) = addb theta (emptysubst, true)
        (* the map is keyed modulo alpha, so it is smaller than the
           theta-list exactly when a redex is repeated *)
        val _ = numItems fmap = length theta orelse raise dupERR theta
        fun vsubs (v as Fv _) = (case peek(fmap,v) of NONE => v | SOME y => y)
          | vsubs (Comb(Rator,Rand)) = Comb(vsubs Rator, vsubs Rand)
          | vsubs (Abs(Bvar,Body)) = Abs(Bvar,vsubs Body)
          | vsubs (c as Clos _) = vsubs (push_clos c)
          | vsubs tm = tm
        fun subs tm =
          case peek(fmap,tm)
           of SOME residue => residue
            | NONE =>
              (case tm
                of Comb(Rator,Rand) => Comb(subs Rator, subs Rand)
                 | Abs(Bvar,Body) => Abs(Bvar,subs Body)
                 | Clos _        => subs(push_clos tm)
                 |   _         => tm)
    in
      (if b then vsubs else subs)
    end
end

(*---------------------------------------------------------------------------*
 *     Instantiate type variables in a term                                  *
 *---------------------------------------------------------------------------*)

fun inst [] tm = tm
  | inst theta tm =
    let fun
       inst1 (bv as Bv _) = bv
     | inst1 (c as Const(_, GRND _)) = c
     | inst1 (c as Const(r, POLY Ty)) =
       (case Type.ty_sub theta Ty
         of SAME => c
          | DIFF ty => Const(r,(if Type.polymorphic ty then POLY else GRND)ty))
     | inst1 (v as Fv(Name,Ty)) =
         (case Type.ty_sub theta Ty of SAME => v | DIFF ty => Fv(Name, ty))
     | inst1 (Comb(Rator,Rand)) = Comb(inst1 Rator, inst1 Rand)
     | inst1 (Abs(Bvar,Body))   = Abs(inst1 Bvar, inst1 Body)
     | inst1 (t as Clos _)      = inst1(push_clos t)
    in
      inst1 tm
    end;

fun dest_comb (Comb r) = r
  | dest_comb (t as Clos _) = dest_comb (push_clos t)
  | dest_comb _ = raise ERR "dest_comb" "not a comb"


(*---------------------------------------------------------------------------
       Making abstractions. list_mk_binder is a relatively
       efficient version for making terms with many consecutive
       abstractions. Works by replacing all free vars to be bound by
       raw Bvs, then adding the binding prefix without going back into
       the body.
  ---------------------------------------------------------------------------*)
local
  fun binder_check binder = (* expect type to be (ty1 -> ty2) -> ty3 *)
     let val (fnty,rty) = Type.dom_rng(type_of binder)
         val _ = Type.dom_rng fnty
         val fntyV = Type.type_vars fnty
         val rtyV = Type.type_vars rty
     in
       if Lib.all (C mem fntyV) rtyV then (fnty,rty) else raise ERR "" ""
     end
     handle HOL_ERR _ => raise ERR "list_mk_binder"
       "expected binder to have type ((ty1 -> ty2) -> ty3) where\
       \ tyvars of ty3 are all in (ty1->ty2)"
  fun binderFn NONE = (fn v => fn (M,_) => (Abs(v,M),Type.ind))
    | binderFn (SOME binder) =
       let val (dty,rty) = binder_check binder
       in fn v => fn (M,Mty) =>
             let val theta = Type.match_type dty (type_of v --> Mty)
             in (Comb (inst theta binder, Abs(v,M)),
                 Type.type_subst theta rty)
             end
       end
  open Redblackmap
  fun enum [] _ A = A
    | enum (h::t) i (vmap,rvs) = enum t (i-1) (insert (vmap,h,i),h::rvs)
  fun lookup v vmap = case peek (vmap,v) of NONE => v | SOME i => Bv i
  fun increment vmap = transform (fn x => x+1) vmap
  fun bind (v as Fv _) vmap k = k (lookup v vmap)
    | bind (Comb(M,N)) vmap k = bind M vmap (fn m =>
                                bind N vmap (fn n => k (Comb(m,n))))
    | bind (Abs(v,M)) vmap k  = bind M (increment vmap)
                                       (fn q => k (Abs(v,q)))
    | bind (t as Clos _) vmap k = bind (push_clos t) vmap k
    | bind tm vmap k = k tm
in
fun list_mk_binder opt =
 let val mk_binder = binderFn opt
 in fn (vlist,tm) =>
    if null vlist then
       tm
    else
    if not (List.all is_var vlist) then
       raise ERR "list_mk_binder" "expected list of variables"
    else
     (let val (vMap, rvlist) = enum vlist (length vlist-1) (mkDict compare, [])
          val raw_tm = bind tm vMap I
          val (final,_) = rev_itlist mk_binder rvlist (raw_tm,type_of tm)
      in
         final
      end
      handle e => raise wrap_exn "Term" "list_mk_binder" e)
 end
end;

val list_mk_abs = list_mk_binder NONE;

fun mk_abs(Bvar as Fv _, Body) =
    let fun bind (v as Fv _) i        = if v=Bvar then Bv i else v
          | bind (Comb(Rator,Rand)) i = Comb(bind Rator i, bind Rand i)
          | bind (Abs(Bvar,Body)) i   = Abs(Bvar, bind Body (i+1))
          | bind (t as Clos _) i      = bind (push_clos t) i
          | bind tm _ = tm (* constant *)
    in
      Abs(Bvar, bind Body 0)
    end
  | mk_abs _ = raise ERR "mk_abs" "Bvar not a variable"


(*---------------------------------------------------------------------------
            Taking terms apart

    These operations are all easy, except for taking apart multiple
    abstractions. It can happen, via beta-conversion or substitution,
    or instantiation, that a free variable is bound by the scope. One
    of the tasks of strip_abs is to sort the resulting mess out.
    strip_abs works by first classifying all the free variables in the
    body as being captured by the prefix bindings or not. Each capturing
    prefix binder is then renamed until it doesn't capture. Then we go
    through the body and replace the dB indices of the prefix with the
    corresponding free variables. These may in fact fall under another
    binder; the renaming of that will, if necessary, get done if that
    binder is taken apart (by a subsequent dest/strip_binder).
 ---------------------------------------------------------------------------*)

local fun peel f (t as Clos _) A = peel f (push_clos t) A
        | peel f tm A =
            case f tm of
              SOME(Abs(v,M)) => peel f M (v::A)
            | otherwise => (A,tm)
      datatype occtype = PREFIX of int | BODY
      fun array_to_revlist A =
        let val top = Array.length A - 1
            fun For i B = if i>top then B else For (i+1) (Array.sub(A,i)::B)
        in For 0 []
        end
      val vi_empty = HOLset.empty (fn ((v1,i1),(v2,i2)) => var_compare(v1,v2))
      fun add_vi viset vi =
         if HOLset.member(viset,vi) then viset else HOLset.add(viset,vi)
      fun trypush_clos (x as Clos _) = push_clos x
        | trypush_clos t = t
in
fun strip_binder opt =
 let val f =
         case opt of
           NONE => (fn (t as Abs _) => SOME t
                     | (t as Clos(_, Abs _)) => SOME (push_clos t)
                     | other => NONE)
               | SOME c => (fn t => let val (rator,rand) = dest_comb t
                                    in if same_const rator c
                                       then SOME (trypush_clos rand)
                                       else NONE
                                    end handle HOL_ERR _ => NONE)
 in fn tm =>
   case peel f tm [] of
     ([], body) => ([], body) (* nothing to unbind: don't traverse the body *)
   | (prefixl, body) =>
   let
     open Uref
     val AV = Uref.new (Redblackmap.mkDict String.compare)
              : ((string,occtype)Redblackmap.dict) Uref.t
     fun peekInsert (key,data) =
        let open Redblackmap
        in case peek (!AV,key)
            of SOME data' => SOME data'
             | NONE       => (AV := insert(!AV,key,data); NONE)
        end
     val prefix = Array.fromList prefixl
     val vmap = curry Array.sub prefix
     val (insertAVbody,insertAVprefix,lookAV,dupls) =
        let open Redblackmap  (* AV is red-black map  of (var,occtype) elems *)
            fun insertl [] _ dupls = dupls
              | insertl (x::rst) i dupls =
                  let val n = fst(dest_var x)
                  in case peekInsert (n,PREFIX i)
                      of NONE => insertl rst (i+1) (dupls)
                       | SOME _ => insertl rst (i+1) ((x,i)::dupls)
                  end
            val dupls = insertl prefixl 0 []
        in ((fn s => (AV := insert (!AV,s,BODY))),         (* insertAVbody *)
            (fn (s,i) => (AV := insert (!AV,s,PREFIX i))), (* insertAVprefix *)
            (fn s => peek (!AV,s)),                        (* lookAV *)
            dupls)
        end
     fun variantAV n =
         gen_variant (fn s => isSome (lookAV s)) "strip_binder" [] n
     fun CVs (v as Fv(n,_)) capt k =
          (case lookAV n
            of SOME (PREFIX i) => k (add_vi capt (vmap i,i))
             | SOME BODY => k capt
             | NONE => (insertAVbody n; k capt))
       | CVs(Comb(M,N)) capt k = CVs N capt (fn c => CVs M c k)
       | CVs(Abs(_,M)) capt k  = CVs M capt k
       | CVs(t as Clos _) capt k = CVs (push_clos t) capt k
       | CVs tm capt k = k capt
     fun unclash insert [] = ()
       | unclash insert ((v,i)::rst) =
           let val v' = variantAV v
               val n' = #1 (dest_var v')
           in Array.update(prefix,i,v')
            ; insert (n',i)
            ; unclash insert rst
           end
     fun unbind (v as Bv i) j k = k (vmap(i-j) handle Subscript => v)
       | unbind (Comb(M,N)) j k = unbind M j (fn m =>
                                  unbind N j (fn n => k(Comb(m,n))))
       | unbind (Abs(v,M)) j k  = unbind M (j+1) (fn q => k(Abs(v,q)))
       | unbind (t as Clos _) j k = unbind (push_clos t) j k
       | unbind tm j k = k tm
 in
     unclash insertAVprefix (List.rev dupls)
   ; unclash (insertAVbody o fst) (HOLset.listItems(CVs body vi_empty I))
   ; (array_to_revlist prefix, unbind body 0 I)
 end
 end
end;

val strip_abs = strip_binder NONE;

local exception CLASH
in
fun dest_abs(Abs(Bvar as Fv(Name,Ty), Body)) =
    let fun dest (v as (Bv j), i)     = if i=j then Bvar else v
          | dest (v as Fv(s,_), _)    = if Name=s then raise CLASH else v
          | dest (Comb(Rator,Rand),i) = Comb(dest(Rator,i),dest(Rand,i))
          | dest (Abs(Bvar,Body),i)   = Abs(Bvar, dest(Body,i+1))
          | dest (t as Clos _, i)     = dest (push_clos t, i)
          | dest (tm,_) = tm
    in (Bvar, dest(Body,0))
       handle CLASH =>
              dest_abs(Abs(variant (free_vars Body) Bvar, Body))
    end
  | dest_abs (t as Clos _) = dest_abs (push_clos t)
  | dest_abs _ = raise ERR "dest_abs" "not a lambda abstraction"
end;

local
open KernelSig
in
fun break_abs(Abs(_,Body)) = Body
  | break_abs(t as Clos _) = break_abs (push_clos t)
  | break_abs _ = raise ERR "break_abs" "not an abstraction";

(* Deliberately skips the uptodate/display check: dest_thy_const is on
   HOL's hot path (BloomApprox term hashing, sdest_monop / sdest_binop,
   Term.dest_const, is_zero and friends).  Retired same-named constants
   are returned with the plain Name here; the pretty-printer applies the
   Globals.oldify decoration via display_name_of_id when it matters. *)
fun dest_thy_const (Const(id,ty)) =
      {Thy = seg_of id, Name = name_of id, Ty = to_hol_type ty}
  | dest_thy_const _ = raise ERR"dest_thy_const" "not a const"

fun dest_thy_constid (Const(id,ty)) =
      {Thy = seg_of id, Name = id, Ty = to_hol_type ty}
  | dest_thy_constid _ = raise ERR"dest_thy_constid" "not a const"

fun break_const (Const p) = (I##to_hol_type) p
  | break_const _ = raise ERR "break_const" "not a const"

fun dest_const (c as Const _) =
    let val {Name,Ty,...} = dest_thy_const c
    in
      (Name,Ty)
    end
  | dest_const _ = raise ERR "dest_const" "not a const"
end

(*---------------------------------------------------------------------------
               Derived destructors
 ---------------------------------------------------------------------------*)

fun rator (Comb(Rator,_)) = Rator
  | rator (Clos(Env, Comb(Rator,_))) = mk_clos(Env,Rator)
  | rator _ = raise ERR "rator" "not a comb"

fun rand (Comb(_,Rand)) = Rand
  | rand (Clos(Env, Comb(_,Rand))) = mk_clos(Env,Rand)
  | rand _ = raise ERR "rand" "not a comb"

val bvar = fst o dest_abs;
val body = snd o dest_abs;


(*---------------------------------------------------------------------------
    Matching (first order, modulo alpha conversion) of terms, including
    sets of variables and type variables to avoid binding.
 ---------------------------------------------------------------------------*)

local
  fun MERR s = raise ERR "raw_match_term" s
  fun free (Bv i) n             = i<n
    | free (Comb(Rator,Rand)) n = free Rand n andalso free Rator n
    | free (Abs(_,Body)) n      = free Body (n+1)
    | free (t as Clos _) n      = free (push_clos t) n
    | free _ _ = true
  fun lookup x ids =
   let fun look [] = if HOLset.member(ids,x) then SOME x else NONE
         | look ({redex,residue}::t) = if x=redex then SOME residue else look t
   in look end
  fun bound_by_scope scoped M = if scoped then not (free M 0) else false
  val tymatch = Type.raw_match_type
  open KernelSig
in
fun RM [] theta = theta
  | RM (((v as Fv(n,Ty)),tm,scoped)::rst) ((S1 as (tmS,Id)),tyS)
     = if bound_by_scope scoped tm
       then MERR "Attempt to capture bound variable"
       else RM rst
            ((case lookup v Id tmS
               of NONE => if v=tm then (tmS,HOLset.add(Id,v))
                                  else ((v |-> tm)::tmS,Id)
                | SOME tm' => if aconv tm' tm then S1
                              else MERR ("double bind on variable "^
                                         Lib.quote n)),
             tymatch Ty (type_of tm) tyS)
  | RM ((Const(c1,ty1),Const(c2,ty2),_)::rst) (tmS,tyS)
      = RM rst
        (if c1 <> c2 then
          let val n1 = id_toString c1
              val n2 = id_toString c2
          in
           MERR ("Different constants: "^n1^" and "^n2)
          end
         else
         case (ty1,ty2)
          of (GRND _, POLY _) => MERR"ground const vs. polymorphic const"
           | (GRND pat,GRND obj) => if pat=obj then (tmS,tyS)
                       else MERR"const-const with different (ground) types"
           | (POLY pat,GRND obj) => (tmS, tymatch pat obj tyS)
           | (POLY pat,POLY obj) => (tmS, tymatch pat obj tyS))
  | RM ((Abs(Fv(_,ty1),M),Abs(Fv(_,ty2),N),_)::rst) (tmS,tyS)
      = RM ((M,N,true)::rst) (tmS, tymatch ty1 ty2 tyS)
  | RM ((Comb(M,N),Comb(P,Q),s)::rst) S = RM ((M,P,s)::(N,Q,s)::rst) S
  | RM ((Bv i,Bv j,_)::rst) S  = if i=j then RM rst S
                                 else MERR "Bound var doesn't match"
  | RM (((pat as Clos _),ob,s)::t) S = RM ((push_clos pat,ob,s)::t) S
  | RM ((pat,(ob as Clos _),s)::t) S = RM ((pat,push_clos ob,s)::t) S
  | RM all others                    = MERR "different constructors"
end

fun raw_match tyfixed tmfixed pat ob (tmS,tyS)
   = RM [(pat,ob,false)] ((tmS,tmfixed), (tyS,tyfixed));

fun norm_subst ((tmS,_),(tyS,_)) =
 let val Theta = inst tyS
     fun del A [] = A
       | del A ({redex,residue}::rst) =
         del (let val redex' = Theta(redex)
              in if residue=redex' then A else (redex' |-> residue)::A
              end) rst
     val tmS' = del [] tmS
 in
   (* Instantiating the redexes can merge two of them -- x:'a and x:'b
      both become x:num -- and Term.subst rejects the repeated redex.
      Keep the later maplet of a pair, which is the one subst acted on:
      del reverses, so that is the earlier entry of tmS.  Only reachable
      when tyS actually substitutes something, so ground matches keep
      the cheap path. *)
   (if null tyS then tmS' else Lib.subst_keep_last aconv tmS', tyS)
 end

fun match_terml tyfixed tmfixed pat ob =
 norm_subst (raw_match tyfixed tmfixed pat ob ([],[]))

val match_term = match_terml [] empty_varset;

(*---------------------------------------------------------------------------
       Must know that ty is the type of tm1 and tm2.
 ---------------------------------------------------------------------------*)

fun prim_mk_eq ty tm1 tm2 = Comb(Comb(inst [Type.alpha |-> ty] eqc, tm1), tm2)

(*---------------------------------------------------------------------------
      Must know that tm1 and tm2 both have type "bool"
 ---------------------------------------------------------------------------*)

fun prim_mk_imp tm1 tm2  = Comb(Comb(imp, tm1),tm2);

(*---------------------------------------------------------------------------
      Take an equality apart, and return the type of the operands
 ---------------------------------------------------------------------------*)

local val tyerr = ERR "dest_eq_ty" "Term not an equality"
      val err = ERR "dest_eq" "Term not an equality"
in
fun dest_eq_ty t =
 let val ((c,M),N) = with_exn ((dest_comb##I) o dest_comb) t tyerr
 in if same_const c eqc
       then (M,N,fst(Type.dom_rng (type_of c)))
       else raise err
 end
fun dest_eq t =
 let val ((c,M),N) = with_exn ((dest_comb##I) o dest_comb) t err
 in
   if same_const c eqc then (M,N) else raise err
 end
end;

(*---------------------------------------------------------------------------
   Full propagation of substitutions.
 ---------------------------------------------------------------------------*)

local val subs_comp = Subst.comp mk_clos
  fun vars_sigma_norm (s,t) =
    case t of
      Comb(Rator,Rand) => Comb(vars_sigma_norm(s, Rator),
                               vars_sigma_norm(s, Rand))
    | Bv i =>
        (case Subst.exp_rel(s,i) of
           (0, SOME v)   => vars_sigma_norm (Subst.id, v)
         | (lams,SOME v) => vars_sigma_norm (Subst.shift(lams,Subst.id),v)
         | (lams,NONE)   => Bv lams)
    | Abs(Bvar,Body) => Abs(Bvar, vars_sigma_norm  (Subst.lift(1,s), Body))
    | Fv _ => t
    | Clos(Env,Body) => vars_sigma_norm (subs_comp(s,Env), Body)
    | _ => t  (* i.e., a const *)
in
fun norm_clos tm = vars_sigma_norm(Subst.id,tm)
end

fun size acc tlist =
    case tlist of
      [] => acc
    | t :: ts => let
      in
        case t of
          Comb(t1,t2) => size (1 + acc) (t1 :: t2 :: ts)
        | Abs(_, b) => size (1 + acc) (b :: ts)
        | Clos _ => size acc (push_clos t :: ts)
        | _ => size (1 + acc) ts
      end
fun term_size t = size 0 [t]

(*---------------------------------------------------------------------------*
 *  Raw syntax prettyprinter for terms.                                      *
 *---------------------------------------------------------------------------*)

val app     = "@"
val lam     = "|"
val dollar  = "$"
val percent = "%"

fun strip_comb t =
    let fun recurse t A =
            case t of
                Comb(f,x) => recurse f (x::A)
              | _ => (t, A)
    in
      recurse t []
    end

datatype pptask = ppTM of term | ppLAM | ppAPP of int | ppS of string
fun pp_raw_term index tm = let
  fun mkAPP [] = [ppAPP 1]
    | mkAPP (ppAPP n :: rest) = ppAPP (n + 1) :: rest
    | mkAPP rest = ppAPP 1 :: rest
  fun pp acc tasklist =
      case tasklist of
          [] => String.concat (List.rev acc)
        | ppTM (Abs(Bvar, Body)) :: rest =>
            pp acc (ppTM Bvar :: ppTM Body :: ppLAM :: rest)
        | ppTM (t as Comb(Rator, Rand)) :: rest =>
          let
            val (f, args) = strip_comb t
          in
            if is_abs f then
              pp acc (ppTM Rator :: ppTM Rand :: mkAPP rest)
            else
              let
                val (letter1,letter2,i) = case f of Bv i => ("u", "b", i)
                                                  | _ => ("U", "B", index f)
              in
                case args of
                    [x] => pp acc (ppTM x :: ppS (letter1 ^ Int.toString i) ::
                                   rest)
                  | [x,y] =>
                    pp acc (ppTM x::ppTM y::
                            ppS (letter2 ^ Int.toString i)::rest)
                  | _ => pp acc (ppTM Rator :: ppTM Rand :: mkAPP rest)
              end
          end
        | ppTM (Bv i) :: rest =>
            pp (dollar ^ Int.toString i :: acc) rest
        | ppTM a :: rest =>
            pp (percent ^ Int.toString (index a) :: acc) rest
        | ppLAM :: rest => pp (lam :: acc) rest
        | ppAPP n :: rest =>
            pp (app ^ (if n = 1 then "" else Int.toString n) :: acc) rest
        | ppS s :: rest =>  pp (s :: acc) rest
in
  pp [] [ppTM tm]
end

fun raw_fold {atom, bv, comb, abs} base tm = let
  fun go p t =
      case t of
          Comb(f, x) =>
          let
            val (a, sa) = go (p + 1) f
            val (b, sb) = go (p + 1 + sa) x
          in (comb p a b, 1 + sa + sb) end
        | Abs(v, body) =>
          let
            val _ = atom (p + 1) v
            val (b, sb) = go (p + 2) body
          in (abs p v b, 2 + sb) end
        | Bv i => (bv p i, 1)
        | Clos _ => go p (norm_clos t)
        | _ => (atom p t, 1)
in
  #1 (go base tm)
end

datatype pospptask = PT of term * int | PLAM | PAPP of int | PS of string
fun write_raw_at {shared, size} base tm = let
  fun index p = case shared p of
                    SOME i => i
                  | NONE => raise ERR "write_raw_at" "atom not in table"
  fun strip t p acc =
      case t of
          Comb(f, x) => strip f (p + 1) ((x, p + 1 + size (p + 1)) :: acc)
        | _ => (t, p, acc)
  fun mkAPP [] = [PAPP 1]
    | mkAPP (PAPP n :: rest) = PAPP (n + 1) :: rest
    | mkAPP rest = PAPP 1 :: rest
  fun pp acc tasklist =
      case tasklist of
          [] => String.concat (List.rev acc)
        | PT (Abs(Bvar, Body), p) :: rest =>
            pp acc (PT (Bvar, p + 1) :: PT (Body, p + 2) :: PLAM :: rest)
        | PT (t as Comb(Rator, Rand), p) :: rest =>
          (case shared p of
               SOME i => pp (percent ^ Int.toString i :: acc) rest
             | NONE =>
               let
                 val rp = p + 1
                 val xp = p + 1 + size rp
                 val (f, fp, args) = strip t p []
                 fun generic () =
                     pp acc (PT (Rator, rp) :: PT (Rand, xp) :: mkAPP rest)
               in
                 if is_abs f then generic ()
                 else
                   let
                     val (letter1,letter2,i) =
                         case f of Bv i => ("u", "b", i)
                                 | _ => ("U", "B", index fp)
                   in
                     case args of
                         [(x, q)] =>
                         pp acc (PT (x, q) :: PS (letter1 ^ Int.toString i) ::
                                 rest)
                       | [(x, q), (y, r)] =>
                         pp acc (PT (x, q) :: PT (y, r) ::
                                 PS (letter2 ^ Int.toString i) :: rest)
                       | _ => generic ()
                   end
               end)
        | PT (Bv i, _) :: rest => pp (dollar ^ Int.toString i :: acc) rest
        | PT (_, p) :: rest => pp (percent ^ Int.toString (index p) :: acc) rest
        | PLAM :: rest => pp (lam :: acc) rest
        | PAPP n :: rest =>
            pp (app ^ (if n = 1 then "" else Int.toString n) :: acc) rest
        | PS s :: rest => pp (s :: acc) rest
in
  pp [] [PT (norm_clos tm, base)]
end
fun write_raw index tm = pp_raw_term index (norm_clos tm)

(*---------------------------------------------------------------------------*
 * Fetching theorems from disk. The following parses the "raw" term          *
 * representation found in exported theory files.                            *
 *---------------------------------------------------------------------------*)

local
datatype lexeme
   = app of int
   | lamb
   | ident of int
   | bvar  of int
   | BV1 of int
   | BV2 of int
   | I1 of int
   | I2 of int

fun wfCheck t =
    let
      val WFERR = ERR "read_raw"
      fun bvType (Fv(_, ty)) = ty
        | bvType _           = raise WFERR "Malformed abs"
      fun synth bv_env tm =
          case tm of
              Clos _      => raise WFERR "Malformed: no Clos allowed"
            | Bv i        => (List.nth(bv_env, i)
                              handle Subscript =>
                                    raise WFERR "Malformed: dangling BV")
            | Fv(_, ty)   => ty
            | Const(_,ty) => to_hol_type ty
            | Comb(f, x)  => let val (d, r) = Type.dom_rng (synth bv_env f)
                             in check bv_env x d; r end
            | Abs(bv,bod) => let val bvty = bvType bv
                             in bvty --> synth (bvty::bv_env) bod end
      and check bv_env (Abs(bv, bod)) exp =
            let val bvty  = bvType bv
                val (d,r) = Type.dom_rng exp
            in if Type.compare(d,bvty) = EQUAL then check (bvty::bv_env) bod r
               else raise WFERR "Ill-typed: bound-variable annotation"
            end
        | check bv_env tm exp =
            if Type.compare(synth bv_env tm, exp) = EQUAL then ()
            else raise WFERR "Ill-typed"
      val _ = synth [] t
    in
      t
    end

local val numeric = Char.contains "0123456789"
in
fun take_numb ss0 =
  let val (ns, ss1) = Substring.splitl numeric ss0
  in case Int.fromString (Substring.string ns)
      of SOME i => (i,ss1)
       | NONE   => raise ERR "take_numb" ""
  end
end;

(* don't allow numbers to be split across fragments *)

fun lexer ss1 =
  case Substring.getc ss1 of
    NONE => NONE
  | SOME (c,ss2) =>
    case c of
        #"|" => SOME(lamb,  ss2)
      | #"%"  => let val (n,ss3) = take_numb ss2 in SOME(ident n, ss3) end
      | #"$"  => let val (n,ss3) = take_numb ss2 in SOME(bvar n,  ss3) end
      | #"U"  => let val (n,ss3) = take_numb ss2 in SOME(I1 n,  ss3) end
      | #"u"  => let val (n,ss3) = take_numb ss2 in SOME(BV1 n,  ss3) end
      | #"B"  => let val (n,ss3) = take_numb ss2 in SOME(I2 n,  ss3) end
      | #"b"  => let val (n,ss3) = take_numb ss2 in SOME(BV2 n,  ss3) end
      | #"@" =>
        (let val (n,ss3) = take_numb ss2 in SOME(app n, ss3) end
         handle HOL_ERR _ => SOME (app 1, ss2))
      |   _   => raise ERR "raw lexer" "bad character";

in
fun read_raw tmv = let
  fun index i = Vector.sub(tmv, i)
  fun parse (stk,ss) =
      case (stk, lexer ss) of
        (_, SOME (bvar n,  rst)) => parse (Bv n::stk,rst)
      | (_, SOME (ident n, rst)) => parse (index n::stk,rst)
      | (stk, SOME (app n, rst)) => doapps n stk rst
      | (t::stk, SOME (I1 n, rst)) => parse (Comb(index n, t) :: stk, rst)
      | (t::stk, SOME (BV1 n, rst)) => parse (Comb(Bv n, t) :: stk, rst)
      | (t2::t1::stk, SOME (I2 n, rst)) =>
          parse (Comb(Comb(index n, t1), t2) :: stk, rst)
      | (t2::t1::stk, SOME (BV2 n, rst)) =>
          parse (Comb(Comb(Bv n, t1), t2) :: stk, rst)
      | (bd::bv::stk, SOME(lam,rst)) => parse (Abs(bv,bd)::stk, rst)
      | (_, SOME(lam, _)) => raise ERR "read_raw" "lam: small stack"
      | ([tm], NONE) => tm
      | ([], NONE) => raise ERR "read_raw" "eof: empty stack"
      | (_, NONE) => raise ERR "read_raw" "eof: large stack"
  and doapps n stk rst =
      if n = 0 then parse (stk,rst)
      else
        case stk of
            x::f::stk => doapps (n - 1) (Comb(f,x)::stk) rst
          | _ =>  raise ERR "read_raw" "app: small stack"

in
  fn s => wfCheck (parse ([], Substring.full s))
end
end (* local *)

(* ----------------------------------------------------------------------
    Is a term up-to-date wrt the theory?
   ---------------------------------------------------------------------- *)

fun uptodate_term t = let
  open Type
  val tsig = termsig ()    (* one snapshot for the whole traversal *)
  (* constants (with their types) already found up to date during this
     traversal, in a direct-mapped cache indexed by the id's epoch, so that
     the repeated constants of a large term cost two pointer comparisons *)
  val csize = 1024
  val cache = Array.array (csize, NONE)
  fun recurse tmlist =
      case tmlist of
        [] => true
      | t::rest => let
        in
          case t of
            Fv(_, ty) => Type.uptodate_type ty andalso recurse rest
          | Const(info, ty) =>
            let
              val slot = KernelSig.epoch_of info mod csize
              val hit = case Array.sub (cache, slot) of
                            SOME (info', ty') =>
                              Portable.pointer_eq (info', info) andalso
                              Portable.pointer_eq (ty', ty)
                          | NONE => false
            in
              if hit then recurse rest
              else if KernelSig.uptodate_id tsig info andalso
                      uptodate_type (to_hol_type ty)
              then (Array.update (cache, slot, SOME (info, ty));
                    recurse rest)
              else false
            end
          | Comb(f,x) => recurse (f::x::rest)
          | Abs(v,bod) => recurse (v::bod::rest)
          | Bv _ => recurse rest
          | Clos _ => recurse (push_clos t :: rest)
        end
in
  recurse [t]
end

datatype lambda =
     VAR of string * hol_type
   | CONST of {Name: string, Thy: string, Ty: hol_type}
   | COMB of term * term
   | LAMB of term * term

fun dest_term M =
  case M of
      Const _ => CONST (dest_thy_const M)
    | Fv p => VAR p
    | Comb p => COMB p
    | Abs _ => LAMB (dest_abs M)
    | Clos _ => dest_term (push_clos M)
    | Bv _ => raise Fail "dest_term applied to bound variable"

fun identical t1 t2 =
  t1 = t2 orelse
  case (t1,t2) of
      (Clos _, _) => identical (push_clos t1) t2
    | (_, Clos _) => identical t1 (push_clos t2)
    | (Const p1, Const p2) => p1 = p2
    | (Fv p1, Fv p2) => p1 = p2
    | (Bv i1, Bv i2) => i1 = i2
    | (Comb(t1,t2), Comb(ta,tb)) => identical t1 ta andalso identical t2 tb
    | (Abs(v1,t1), Abs (v2, t2)) => v1 = v2 andalso identical t1 t2
    | _ => false

end (* Term *)
