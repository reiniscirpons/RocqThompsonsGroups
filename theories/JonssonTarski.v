From HB Require Import structures.
Require Import ssreflect ssrbool ssrfun.
From mathcomp Require Import eqtype ssrnat zify choice generic_quotient seq.
Open Scope quotient_scope.
Require Import FunctionalExtensionality.

(* Z-ify: to make a ring like the integers, i.e. to make it be usable with lia
(it also imports lia) *)

(* Luna attempt at making the free jonsson tarski algeba. the node operator is usually called 
lambda in the literature and the child operators are usually called alpha_0 alpha_1. dont know if 
we should imitate that or stick to this. (might matter if/when we change arity) *)

Inductive jt_expression :=
| JEmpty: jt_expression
| JNode: jt_expression -> jt_expression -> jt_expression
| JLeft: jt_expression -> jt_expression
| JRight: jt_expression -> jt_expression.

Scheme Equality for jt_expression.

(*

   act: jt_expression -> Cantor -> Cantor

   act t gamma :=
   match t with
   | JEmpty => gamma
   | JNode tl tr =>
    if gamma starts with 0 then
      act tl gamma
    else
      act tr gamma
   | JLeft t' =>
     prepend 0 to (act t' gamma)
   | JRight t' =>
     prepend 1 to (act t' gamma)
   end.

   A reduced expression is
   Node (Node (Node ...) Node ...)
   and the leaves are
   words in JLeft and JRight

*)


(* In general, all mathcomp functions for naturals are suffixed with "n",
   so if something doesnt work with nats, try adding n. *)
(*Print max.*)
(*Print maxn.*)
(*Check lt: nat -> nat -> Prop.*)
(*Check ltn: nat -> nat -> bool.*)

Fixpoint jt_depth (t : jt_expression) : nat :=
  match t with
  | JEmpty => 0
  | JNode a b =>
      S (maxn (jt_depth a) (jt_depth b))
  | JLeft x =>
      S (jt_depth x)
  | JRight x =>
      S (jt_depth x)
  end.

  (* tactic_name: variable_name 
     dropping variable name from the hypothesis into "the stack" 

     tactic_name => variable_name
     taking the variable from the stack into the hypotheses

     /= is the same as simpl, but you can use it after => in-between introducing
     vars

     // - try to close goal automatically (does some simplification under the
     hood)

     by some_sequence_of_steps - do some_sequence_of_steps and then try to
     close the goal.
  *)

#[deprecated(since="2026-09-10", note="Use depth_at_zero_is_empty instead.")]
Lemma depth_at_most_zero_is_empty (x : jt_expression):
  (jt_depth x <= 0) -> x = JEmpty.
Proof.
  case x.
  all: try by [].
Qed.

Search (_ <= 0) (_ = _).

Locate "==".
Print eq_op.
Check @eq_op: forall (T: eqType), T -> T -> bool.
Locate "=".
Check @eq: forall (T: Type), T -> T -> Prop.
Check eqP.

Check eqType.

(* 
  Sorts: SProp \subset Prop \subset Set = Type_0 \subset Type_1 ...)
  Types: Inhabitants of a sort, e.g.
    bool: Type, so bool is a type but not a sort.
    x = y: Prop, so the statement x = y is also a type.
  Instances of Types, inhabants of a type, e.g. true: bool, H: x = y.

  For very important logic reasons, sorts can't be types.
  If Type: Type holds, then you get the Russel's paradox type things,
  and that's bad (well, opinions).
*)

(* 
  stmt: Prop,
  H1, H2: stmt (two different proofs of stmt)
  H2 = H2 may or may not hold (and its undecidable)

  In HoTT (as far as I understand)
  The interpretation of H1, H2: A -> B is that there are two paths
  H1 and H2 from A to B in some ambient space that A and B inhabit.
  Two proofs are "the same" if they are homotopy equivalent in the space,
  there is a continuous deformation of one into the other.
  Two proofs being different means that there is something preventing such
  a homotopy (like a hole in the space).

  stmt: SProp,
  H1, H2: stmt (two different proofs of stmt)
  H2 = H2 always holds

  There is a price to pay, but its not too bad.

  The usual advice is, if the property is actually decidable, then
  just prove a reflection lemma and use bool instead.

  stmt: T -> bool
  H1, H2: stmt x
  H1 = H2 because of bool_irrelevance

  Record foo T := Bar {
    x: T;
    baz: stmt x
  }
  stmt x is a notation for (stmt x = true)

  See 
  https://rocq-prover.org/doc/V9.2.0/refman/addendum/sprop.html#sprop
  for more details
*)



Check bool_irrelevance.


(* reflect P b \approx P <-> b = true

In ssreflect you usually need to prepend a "/" to a reflection lemma
to use it as an if and only if e.g. /eqP instead of eqP.
*)
Goal forall (T: eqType) (x y: T), x = y -> x == y.
Proof.
  (*by move => T x y /eqP.*)

  move => T x y H.
  by apply /eqP.
Qed.

Goal forall (P Q: nat -> Prop) (n: nat)
  (H: Q n <-> P n)
  (H': (Q n -> P n) -> P n.+1),
  P n.+1.
Proof.
  move => P Q n H H'.
  (*apply H'; apply H.*)
  exact: (H' H.1).
Qed.
Print reflect.

(*
ReflectT proofP: reflect P true
reflect P true: Set = Type_0
ReflectF proofNotP: reflect P false
*)

Lemma depth_at_zero_is_empty (x : jt_expression):
  jt_depth x = 0 -> x = JEmpty.
Proof. by case x. Qed.

(* Use Search when possible to find if goal is already proved *)
(* Search (?x <= ?x). *)

(*Lemma ref_leq: forall (n:nat), n<=n.*)
(*Proof.*)
(*by lia.*)
(*Qed.*)

(* Reflexivity *)
#[deprecated(since="2026-09-10", note="Use eqxx instead.")]
Lemma jt_expression_beq_refl : reflexive jt_expression_beq.
Proof.
  by elim => /= [|xl -> xr ->||].
Qed.

Print jt_expression_beq.


(* Symmetry *)
#[deprecated(since="2026-09-10", note="Use eq_sym instead.")]
Lemma jt_expression_beq_sym : symmetric jt_expression_beq.
Proof.
  elim => [|xl Hl xr Hr|w Hw|w Hw]; case => //.
  move => yl yr /=.
  by rewrite Hl Hr.
Qed.


(* Transitivity *)
#[deprecated(since="2026-09-10", note="Use /eqP and transitivity instead.")]
Lemma jt_expression_beq_trans : transitive jt_expression_beq.
Proof.
  elim => [|yl Hl yr Hr|w Hw|w Hw] x z; case: x; case: z => //.
  - by move => zl zr xl xr /= /andP [/Hl {}Hl /Hr {}Hr] /andP [/Hl -> /Hr ->].
  - by move => zl zr /Hw {}Hw /Hw.
  - by move => xl xr /Hw {}Hw /Hw.
Qed.


(*Lemma jt_expression_beqP: forall x y,*)
(*  reflect (x = y) (jt_expression_beq x y).*)
(*Proof.*)
(*  move => x y; apply (iffP idP) => [|->];*)
(*    last by apply jt_expression_beq_refl.*)
(*  elim: x y => [|xl Hl xr Hr|w Hw|w Hw]; case => //=.*)
(*  - by move => yl yr /andP [/Hl -> /Hr ->].*)
(*  - by move => y /Hw ->.*)
(*  - by move => x /Hw ->.*)
(*Qed.*)

(*Check Equality.Mixin.*)
(*Lemma jt_expression_beq_axiom :*)
(*  Equality.axiom jt_expression_beq.*)
(*Proof.*)
(*  move=> x y.*)
(*  case: (jt_expression_eq_dec x y) => [->|H].*)
(*  - exact: jt_expression_beqP.*)
(*  - exact: jt_expression_beqP.*)
(*Qed.*)
(*Definition jt_expression_eqMixin : Equality.mixin_of jt_expression :=*)
(*  Equality.Mixin jt_expression_beq_axiom.*)
(**)
(*Definition jt_expression_eqType : eqType :=*)
(*  Equality.Pack (Equality.Class jt_expression_eqMixin).*)


Lemma jt_expression_beqP : Equality.axiom jt_expression_beq.
Proof.
  move => x y; apply (iffP idP) => [|->];
    last by apply jt_expression_beq_refl.
  elim: x y => [|xl Hl xr Hr|w Hw|w Hw]; case => //=.
  - by move => yl yr /andP [/Hl -> /Hr ->].
  - by move => y /Hw ->.
  - by move => x /Hw ->.
Qed.

HB.instance Definition _ := hasDecEq.Build jt_expression jt_expression_beqP.

Fixpoint jt_reduce_exp (t : jt_expression) : jt_expression :=
  match t with
  | JEmpty => JEmpty
  | JNode a b => 
      match jt_reduce_exp a, jt_reduce_exp b with
      | JLeft x, JRight y => if (jt_expression_beq x y) then x else JNode (JLeft x) (JRight y)
      | x, y => JNode x y
      end
  | JLeft x =>
      match jt_reduce_exp x with
      | JNode a b => a
      | y => JLeft y
      end
  | JRight x =>
      match jt_reduce_exp x with
      | JNode a b => b
      | y => JRight y
      end
  end.

Lemma reducing_reduces_depth (t : jt_expression) : jt_depth (jt_reduce_exp t) <= jt_depth t.
Proof.
  elim: t => [//|xl Hl xr Hr|w Hw|w Hw] /=.
  - move: Hl Hr.
    case: (jt_reduce_exp xl); case: (jt_reduce_exp xr) => /=; try lia.
    move => yl yr.
    (* case: ifP does cases on the condition of first if ... then block. *)
    by case: ifP => /=; lia.
  - by move: Hw; case (jt_reduce_exp w) => /=; lia.
  - by move: Hw; case (jt_reduce_exp w) => /=; lia.
Qed.

Definition is_reduced (x: jt_expression): bool :=
  jt_expression_beq x (jt_reduce_exp x).


Lemma depth_ind: forall (P: jt_expression -> Prop),
  (forall t, (forall t', jt_depth t' < jt_depth t -> P t') -> P t) ->
  forall t, P t.
Proof.
  move => P IH t.
  have: (exists n, jt_depth t = n); first by exists (jt_depth t).
  move => [n].
  elim/ltn_ind: n t => n IH' t Ht.
  apply IH; rewrite Ht => t' Ht'.
  by apply IH' with (jt_depth t').
Qed.

Lemma jt_reduction_is_idempotent:
  forall x, jt_reduce_exp (jt_reduce_exp x) = jt_reduce_exp x.
Proof.
  move => x; set n := jt_depth x; have: (jt_depth x = n) => [//|].
  move: x n => x n; elim/ltn_ind: n x.
  case => [_ x /depth_at_zero_is_empty -> //|n IH [//|xl xr|xw|xw] [] /=].
  - Search maxn (_ <= _).
  - move => H; move: (leqnn n); rewrite -{1}H geq_max => /andP [/IH Hl /IH Hr].
    (*TODO(reiniscirpons): can we do this nicer?*)
    move: (Hr xr Logic.eq_refl) => {Hr}; move: (Hl xl Logic.eq_refl) => {Hl}.
    case: (jt_reduce_exp xl) => [/= _ -> //|xll xlr /= -> -> //|xlw|xlw /= -> -> //].
    case: (jt_reduce_exp xr) => [/= -> //|||];
    admit.
    (*TODO(reiniscirpons): is there a more idiomatic way to do this? *)
  - move/IH; rewrite leqnn => H; move/H: is_true_true.
    case: (jt_reduce_exp xw) => [//|xwl xwr|xww /= -> //|xww /= -> //].
    admit.
  - move/IH; rewrite leqnn => H; move/H: is_true_true.
    case: (jt_reduce_exp xw) => [//|xwl xwr|xww /= -> //|xww /= -> //].
    admit.



  (*elim/depth_ind; case => [//|xl xr IH|w IH|w IH] /=.*)
  (*- have: (jt_reduce_exp (jt_reduce_exp xr)) = jt_reduce_exp xr;*)
  (*    first by apply IH => /=; lia.*)
  (*  have: (jt_reduce_exp (jt_reduce_exp xl)) = jt_reduce_exp xl;*)
  (*  first by apply IH => /=; lia.*)
  (*  case: (jt_reduce_exp xl) => [_ /= -> //|xll xlr|xlw|xlw].*)
  (*    + by case: (jt_reduce_exp xr) =>*)
  (*        [/= -> //|xrl xrr /= -> -> //|xrw /= -> -> //|xrw /= -> -> //].*)
  (*    + case: (jt_reduce_exp xr) =>*)
  (*        [/= -> //|xrl xrr /= -> -> //|xrw /= -> -> //|xrw].*)
  (*      case: ifP => [/jt_expression_beqP -> /=|/= Hneq -> ->];*)
  (*        last by rewrite Hneq.*)
  (*      case Hrw: (jt_reduce_exp xrw) => [|xrwl xrwr|xrww|xrww].*)
  (*      * by case.*)
  (*      * move => Hrwl Hrwr; move: Hrw; rewrite Hrwl Hrwr => H.*)
  (*        have: (jt_reduce_exp (jt_reduce_exp xrw) = jt_reduce_exp xrw).*)
  (*          apply IH; admit.*)
  (*        rewrite {1}H /= H jt_expression_beq_refl //.*)
  (*      * by case.*)
  (*      * by case.*)
  (*    + case: (jt_reduce_exp xr) =>*)
  (*      [/= -> //|xrl xrr /= -> -> //|xrw /= -> -> //|xrw /= -> -> //].*)
  (*- have: (jt_reduce_exp (jt_reduce_exp w)) = jt_reduce_exp w;*)
  (*    first by apply IH => /=; lia.*)
  (*    case: (jt_reduce_exp w) => [//|wl wr /=|ww /= -> //|ww /= -> //].*)
  (*    case: (jt_reduce_exp wl) => [[] //|wll wlr [] //|wlw|wlw []//].*)
  (*    case Hrw: (jt_reduce_exp wr) => [|wrl wrr|wrw|wrw].*)
  (*      * by case.*)
  (*      * by case.*)
  (*      * by case.*)
  (*      * case: ifP => [|_ [] //]. admit.*)
  (*- have: (jt_reduce_exp (jt_reduce_exp w)) = jt_reduce_exp w;*)
  (*    first by apply IH => /=; lia.*)
  (*    case: (jt_reduce_exp w) => [//|wl wr /=|ww /= -> //|ww /= -> //].*)
  (*    case: (jt_reduce_exp wl) => [[] //|wll wlr [] //|wlw|wlw []//].*)
  (*    case Hrw: (jt_reduce_exp wr) => [|wrl wrr|wrw|wrw].*)
  (*      * by case.*)
  (*      * by case.*)
  (*      * by case.*)
  (*      * case: ifP => [|_ [] //]. admit.*)
Admitted.
    

Lemma jt_reduction_is_reduced:
  forall x, is_reduced (jt_reduce_exp x).
Proof.
intro x; apply/jt_expression_beqP; by rewrite (jt_reduction_is_idempotent x).
Qed.

Lemma jt_reduce_of_reduced :
  forall x, is_reduced x = true -> jt_reduce_exp x = x.
Proof.
move => x hx; apply/ jt_expression_beqP; rewrite (jt_expression_beq_sym (jt_reduce_exp x) x) //.
Qed.

Definition jt_equiv' : rel jt_expression :=
  fun x y => jt_expression_beq (jt_reduce_exp x) (jt_reduce_exp y).
(* Reflexivity *)
Lemma jt_equiv'_refl : reflexive jt_equiv'.
Proof.
  move=> x.
  exact : jt_expression_beq_refl (jt_reduce_exp x).
Qed.
(* Symmetry *)
Lemma jt_equiv'_sym : symmetric jt_equiv'.
Proof.
  move=> x y.
  exact : jt_expression_beq_sym (jt_reduce_exp x) (jt_reduce_exp y).
Qed.
(* Transitivity *)
Lemma jt_equiv'_trans : transitive jt_equiv'.
Proof.
  move=> x y z.
  exact : jt_expression_beq_trans (jt_reduce_exp x) (jt_reduce_exp y) (jt_reduce_exp z).
Qed.
Definition jt_equiv := EquivRel jt_equiv' jt_equiv'_refl jt_equiv'_sym jt_equiv'_trans.

#[deprecated(since="2026-09-10", note="Use jt_elt instead.")]
Definition jt_reduced_elt := { x : jt_expression | is_reduced x = true }.

Definition jt_elt := { x : jt_expression | is_reduced x = true }.

Definition jt_pi (x : jt_expression) : jt_elt :=
   exist is_reduced (jt_reduce_exp x) (jt_reduction_is_reduced x).
Definition jt_repr (q : jt_elt) : jt_expression := sval q.
Lemma jt_reprK : cancel jt_repr jt_pi.
Proof.
  move=> q; apply: val_inj.
  rewrite /jt_repr /jt_pi.
  exact: (jt_reduce_of_reduced (sval q) (proj2_sig q)).
Qed.

HB.instance Definition _ := isQuotient.Build jt_expression jt_elt jt_reprK.

(*Fixpoint jt_encode (x : jt_expression) : GenTree.tree unit :=*)
(*  match x with*)
(*  | JEmpty => GenTree.Leaf tt*)
(*  | JNode x y => GenTree.Node 0 (cons (jt_encode x) (cons (jt_encode y) [::]))*)
(*  | JLeft x => GenTree.Node 1 [:: jt_encode x]*)
(*  | JRight x => GenTree.Node 2 [:: jt_encode x]*)
(*  end.*)
(*Fixpoint jt_decode (t : GenTree.tree unit) : option jt_expression :=*)
(*  match t with*)
(*  | GenTree.Leaf _ => Some JEmpty*)
(*  | GenTree.Node 0 [:: x; y] =>*)
(*      if jt_decode x is Some x' then*)
(*        if jt_decode y is Some y' then*)
(*          Some (JNode x' y')*)
(*        else None*)
(*      else None*)
(*  | GenTree.Node 1 [:: x] =>*)
(*      if jt_decode x is Some x' then*)
(*        Some (JLeft x')*)
(*      else None*)
(*  | GenTree.Node 2 [:: x] =>*)
(*      if jt_decode x is Some x' then*)
(*        Some (JRight x')*)
(*      else None*)
(*  | _ => None*)
(*  end.*)
(*Lemma jt_decodeK : pcancel jt_encode jt_decode.*)
(*Proof.*)
(*  elim => [|x IHx y IHy|x IHx|x IHx] /=.*)
(*  - by [].*)
(*  - by rewrite IHx IHy.*)
(*  - by rewrite IHx.*)
(*  - by rewrite IHx.*)
(*Qed.*)
(*Definition jt_decode' (t : GenTree.tree unit) : jt_expression :=*)
(*  odflt JEmpty (jt_decode t).*)
(*Lemma jt_decodeK' :*)
(*  forall x : jt_expression,*)
(*    jt_decode' (jt_encode x) = x.*)
(*Proof.*)
(*  move=> x.*)
(*  rewrite /jt_decode'.*)
(*  move: (jt_decodeK x).*)
(*  case: (jt_decode (jt_encode x)) => [y|] //=.*)
(*  move=> H.*)
(*  by inversion H.*)
(*Qed.*)
(**)
(*#[hnf] HB.instance Definition _ := Choice.copy (jt_expression) (pcan_type jt_decodeK).*)
(**)
(*Lemma jt_enc_condition :*)
(*  forall x : jt_expression,*)
(*    jt_equiv' x x ->*)
(*    jt_equiv' (jt_decode' (jt_encode x)) x.*)
(*Proof.*)
(*  move=> x _.*)
(*  rewrite (jt_decodeK' x).*)
(*  exact: jt_equiv'_refl.*)
(*Qed.*)

(*Definition jt_encModRel :*)
(*  encModRel jt_decode' jt_encode jt_equiv :=*)
(*  @EncModRelPack*)
(*    jt_expression*)
(*    (GenTree.tree unit)*)
(*    jt_decode'*)
(*    jt_encode*)
(*    jt_equiv*)
(*    jt_equiv'*)
(*    (EncModRelClassPack*)
(*      jt_enc_condition*)
(*      (fun x y => erefl)).*)

(*Definition jt_expression_choiceType :=*)
(*  Choice.Pack*)
(*    (Choice.Class*)
(*      (HB_unnamed_factory_6 jt_decodeK)*)
(*      (eqtype.HB_unnamed_mixin_14 jt_decodeK)).*)
(**)
(*Canonical jt_expression_choiceType.*)

(*Definition jt_elt := {eq_quot jt_equiv}.*)
Definition jt_proj : jt_expression -> jt_elt :=
  @pi jt_expression jt_elt.

#[deprecated(since="2026-09-10", note="Use jt_rep instead.")]
Definition jt_rep_temp (q : jt_elt) : jt_expression := repr q.

Definition jt_rep (q : jt_elt) : jt_expression := repr q.

#[deprecated(since="2026-09-10", note="Use reprK instead.")]
Lemma jt_proj_rep_temp_cancel (x: jt_elt): jt_proj (jt_rep_temp x) = x.
Proof.
  exact: reprK.
Qed.

(*#[deprecated(since="2026-09-10", note="Use eqmodP instead.")]*)
(*Lemma jt_proj_ker (x y: jt_expression): *)
(*jt_proj x = jt_proj y <-> jt_equiv x y.*)
(*Proof.*)
(*  split.*)
(*  - by move /eqmodP.*)
(*  - by move/eqmodP.*)
(*Qed.*)

(*Definition jt_rep (q : jt_elt) : jt_expression :=*)
(*  jt_reduce_exp (jt_rep_temp q).*)

#[deprecated(since="2026-09-10", note="Use reprK instead.")]
Lemma jt_proj_rep_cancel (x: jt_elt): jt_proj (jt_rep x) = x.
Proof.
Admitted.

#[deprecated(since="2026-09-10", note="Hopefully we can avoid using it?")]
Lemma jt_rep_proj_cancel (x: jt_expression): jt_rep (jt_proj x) = jt_reduce_exp x.
Proof.
Admitted.

(* TODO(reiniscirpons): WTF, ask someone about this. *)
Lemma jt_rep_proj_cancel_mod (x: jt_expression): jt_rep (jt_proj x) = x %[mod jt_elt].
Proof.
  symmetry.
  move: (piP jt_elt x) => H.
  inversion H.
  apply H0.
Qed.

#[deprecated(since="2026-09-10", note="Use lift_op1 instead.")]
Definition quotient_pass_func (f: jt_expression-> jt_expression): jt_elt -> jt_elt :=
 (fun x => jt_proj (f (jt_rep x))).

#[deprecated(since="2026-09-10", note="Use lift_op2 instead.")]
Definition quotient_pass_2func
  (f : jt_expression -> jt_expression -> jt_expression)
  : jt_elt -> jt_elt -> jt_elt :=
  (fun x y => jt_proj (f (jt_rep x) (jt_rep y))).

Definition jt_gen : jt_elt := jt_proj JEmpty.

Definition jt_alpha_0: jt_elt -> jt_elt := lift_op1 jt_elt JLeft.
Definition jt_alpha_1 : jt_elt -> jt_elt := lift_op1 jt_elt JRight.
Definition jt_lambda : jt_elt -> jt_elt -> jt_elt := lift_op2 jt_elt JNode.

(* TODO(reiniscirpons): Add a computational spec?*)
