open HolKernel boolLib

local open mlFeature mlMatrix mlNearestNeighbor mlNeuralNetwork
  mlTacticData mlThmData mlTreeNeuralNetwork mlReinforce in end

open aiLib psTermGen mlTreeNeuralNetwork;

(* split_string retries a character that ended a partial match *)
val _ = testutils.tprint "aiLib.split_string after a partial match";
val _ =
  if split_string "Theory." "vyperASTTheory.expr_induction" =
     ("vyperAST", "expr_induction")
  then testutils.OK () else testutils.die "FAILED";

val _ = testutils.tprint "aiLib.topo_sort and sort_thyl";
val _ =
  let
    val sort = topo_sort Int.compare
    val graph = [(4,[0,0,3]), (2,[0]), (1,[]), (0,[]), (3,[2]),
                 (0,[1]), (5,[1])]
    fun blocked f x = (f x; false)
      handle HOL_ERR e =>
        Feedback.top_structure_of e = "aiLib" andalso
        Feedback.top_function_of e = "topo_sort" andalso
        Feedback.message_of e = "loop or missing nodes"
    val thys = "-" :: ancestry "-"
    val expected = topo_sort String.compare (map (fn t => (t, ancestry t)) thys)
  in
    if sort graph = [1,0,2,0,5,3,4] andalso
       blocked sort [(1,[2]), (2,[1])] andalso
       blocked sort [(1,[2])] andalso
       sort_thyl thys = expected andalso
       sort_thyl ["min"] = ["min"] andalso
       blocked sort_thyl ["bool"]
    then testutils.OK () else testutils.die "FAILED"
  end;

(* operators *)
val vx = mk_var ("x",alpha);
val vy = mk_var ("y",alpha);
val vz = mk_var ("z",alpha);
val vf = mk_var  ("f", rpt_fun_type 3 alpha);
val vg = mk_var  ("g", rpt_fun_type 2 alpha);
val vhead = mk_var ("head_", rpt_fun_type 2 alpha);
val varl = [vx,vy,vz,vf,vg];

(* examples *)
val terml = gen_term varl (8,alpha);
fun test tm = can (find_term (fn x => term_eq x vx)) tm;
val (pos,neg) = partition test terml;
val (pos',neg') = (map_assoc (fn x => 1.0) pos, map_assoc (fn x => 0.0) neg);
val ex = map (fn (a,b) => [(mk_comb (vhead,a),[b])]) (pos' @ neg');
val (trainex,testex) = part_pct 0.9 (shuffle ex);

(* TNN *)
val nlayer = 1;
val dim = 16;
val randtnn = random_tnn_std (nlayer,dim) (vhead :: varl);

(* training *)
val trainparam =
  {ncore = 1, verbose = true, learning_rate = 0.02, batch_size = 16, nepoch = 2};
val schedule = [trainparam];
val tnn = train_tnn schedule randtnn (trainex,testex);

val trainparam =
  {ncore = 2, verbose = true, learning_rate = 0.02, batch_size = 16, nepoch = 2};
val schedule = [trainparam];
val tnn = train_tnn schedule randtnn (trainex,testex);
