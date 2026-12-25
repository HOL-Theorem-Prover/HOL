(* =====================================================================
 * FILE          : Ho_Net.sml
 * DESCRIPTION   : Implementation of term nets, from GTT.
 *
 * AUTHOR        : Somebody in the ICL group.
 * DATE          : August 26, 1991
 * MODIFIED      : Sept 5, 1992, to use deBruijn representation
 *
 * MODIFIED     : Donald Syme, 1995, to add assumption-bound variables.
 *
 * Assumption bound variables are for storing rewrites like
 *  [x=0] |- x = 0.
 * Since "x" is free in the assumptions, this rewrite should only match
 * terms which are exactly "x" on the left.  The old termnets chose this
 * rewrite to try to rewrite every term!!
 *
 * This only becomes really important when you have contextual rewriting.
 *
 * MODIFIED    : Donald Syme, November 1995, to be keyed up to higher order
 *               matching, based on JRH's code from GTT.
 * ===================================================================== *)

structure Ho_Net :> Ho_Net =
struct


open HolKernel boolSyntax;

val ERR = mk_HOL_ERR "Ho_Net";

(*--------------------------------------------------------------------
 * Labels ascribed to head-operators of terms.
 *-------------------------------------------------------------------*)

datatype term_label
   = Vnet
   | FVnet of string * int
   | Cnet of string * string * int
   | Lnet of int;

fun label_cmp p =
    case p of
      (Vnet, Vnet) => EQUAL
    | (Vnet, _) => LESS
    | (_, Vnet) => GREATER
    | (FVnet f1, FVnet f2) => pair_compare (String.compare, Int.compare)
                                           (f1, f2)
    | (FVnet _, _) => LESS
    | (_, FVnet _) => GREATER
    | (Cnet (nm1,thy1,n1), Cnet(nm2,thy2,n2)) => let
      in
        case String.compare (nm1, nm2) of
          EQUAL => (case String.compare(thy1, thy2) of
                      EQUAL => Int.compare(n1, n2)
                    | x => x)
        | x => x
      end
    | (Cnet _, Lnet _) => LESS
    | (Lnet _, Cnet _) => GREATER
    | (Lnet n1, Lnet n2) => Int.compare(n1, n2)


fun stored_label (fvars,tm) =
  let val (oper,args) = strip_comb tm
      val args' = map (fn x => (fvars,x)) args
  in case dest_term oper
      of CONST {Name,Thy,...} => (Cnet(Name,Thy,length args),args')
       | LAMB (Bvar,Body) => (Lnet(length args),
                              (op_set_diff aconv fvars [Bvar],Body)::args')
       | VAR (Name,_) =>
          if op_mem aconv oper fvars then
            (FVnet(Name,length args),args')
          else (Vnet,[])
       | _ => fail()
    end;

structure LabelTab = Table(struct
  type key = term_label
  val ord = label_cmp
  fun pp _ = HOLPP.add_string "<term_label>"
end)

fun label_for_lookup tm =
  let val (oper,args) = strip_comb tm
  in case dest_term oper
      of CONST {Name,Thy,...} => (Cnet(Name,Thy,length args),args)
       | LAMB (Bvar,Body) => (Lnet(length args),Body::args)
       | VAR (Name,_) => (FVnet(Name,length args),args)
       | _ => fail()
  end;

(* double constructor design may seem redundant but it allows us to avoid
   a value polymorphism problem, and have a simple value for empty.
   If you try
     val empty = NODE(mkDict label_cmp, [])
   then empty can't be fully polymorphic, thanks to the call to
   mkDict. *)
datatype 'a net = NODE of 'a net LabelTab.table * 'a list
                | EMPTY of 'a list

val empty = EMPTY []



fun edges (NODE(es, _)) = es
  | edges (EMPTY _) = LabelTab.empty
fun tips (NODE(_, ts)) = ts
  | tips (EMPTY ts) = ts
fun add_tip e (NODE(es, tips)) = NODE(es, e::tips)
  | add_tip e (EMPTY tips) = EMPTY (e::tips)

fun check_edge(NODE(es, _), label) = LabelTab.lookup es label
  | check_edge(EMPTY _, label) = NONE
fun new_edge(NODE(es, ts), label, n) = NODE(LabelTab.update (label, n) es, ts)
  | new_edge(EMPTY ts, label, n) =
      NODE(LabelTab.update (label, n) LabelTab.empty, ts)


fun net_update (elem, tms:(term list * term) list, net) =
   case tms of
     [] => add_tip elem net
   | tm::rtms =>
        let val (label,ntms) = stored_label tm
            val child = case check_edge(net, label) of
                          NONE => empty
                        | SOME n => n
            val new_child = net_update(elem,ntms @ rtms,child)
        in
          new_edge(net, label, new_child)
        end;

fun follow (tms, net) =
   case tms
    of [] => tips net
     | tm::rtms =>
        let val (label,ntms) = label_for_lookup tm
            val collection =
                case check_edge(net, label) of
                  NONE => []
                | SOME child => follow(ntms @ rtms, child)
        in
          collection @
          (case check_edge(net, Vnet) of
             NONE => []
           | SOME n' => follow(rtms,n'))
        end;

fun enter (fvars,tm,elem) net = net_update(elem,[(fvars,tm)],net);

fun lookup tm net = follow([tm],net);

fun merge_nets (n1, n2) = let
  fun add_node (lab, net) m =
      case LabelTab.lookup m lab of
        SOME net' => LabelTab.update (lab, merge_nets(net, net')) m
      | NONE => LabelTab.update (lab, net) m
in
  NODE (LabelTab.fold add_node (edges n2) (edges n1), tips n1 @ tips n2)
end

fun fold' f n A =
    case n of
        NODE (children, vals) =>
        let val A1 = Portable.foldl' f vals A
        in
          LabelTab.fold (fn (_, n) => fn A => fold' f n A) children A1
        end
      | EMPTY vs => Portable.foldl' f vs A

(* Shares every node from which [P] removes nothing.  [LabelTab.map] is
   the quickest way through a node's children, and its result is kept
   only where a child changed.  Most nodes hold no entry or one, which
   are tested here, quicker than by a call to [filter_shared]. *)
fun vfilter P n =
    let
      fun filter [] = []
        | filter (vals as [v]) = if P v then vals else []
        | filter vals = filter_shared P vals
    in
      case n of
          NODE (children, vals) =>
          let
            val changed = ref false
            fun filter_child _ child =
              let val child' = vfilter P child
              in
                if Portable.pointer_eq (child, child') then ()
                else changed := true;
                child'
              end
            val children' = LabelTab.map filter_child children
            val vals' = filter vals
          in
            if not (!changed) andalso Portable.pointer_eq (vals, vals')
            then n
            else if LabelTab.is_empty children' then EMPTY vals'
            else NODE (children', vals')
          end
        | EMPTY vs =>
          let val vs' = filter vs
          in if Portable.pointer_eq (vs, vs') then n else EMPTY vs' end
    end

(* Filters only the entries [enter] stores under the key [(fvars,tm)]:
   where [P] keeps every other entry, every lookup and fold gives what
   [vfilter P] gives *)
fun vfilter_at (fvars, tm) P net =
    let
      fun walk [] n =
          let
            val vals = tips n
            val vals' = filter_shared P vals
          in
            if Portable.pointer_eq (vals, vals') then n
            else
              case n of
                  NODE (children, _) => NODE (children, vals')
                | EMPTY _ => EMPTY vals'
          end
        | walk (tm :: rtms) n =
          let
            val (label, ntms) = stored_label tm
          in
            case check_edge (n, label) of
                NONE => n
              | SOME child =>
                let val child' = walk (ntms @ rtms) child
                in
                  if Portable.pointer_eq (child, child') then n
                  else new_edge (n, label, child')
                end
          end
    in
      walk [(fvars, tm)] net
    end

end (* struct *)
