From HB Require Import structures.
Require Import RelationClasses Morphisms.
From Stdlib Require Import Relations.
Require Import ssreflect ssrbool ssrfun.
From mathcomp Require Import eqtype ssrnat zify choice seq.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Inductive jt_expression :=
| JEmpty: jt_expression
| JNode: jt_expression -> jt_expression -> jt_expression
| JLeft: jt_expression -> jt_expression
| JRight: jt_expression -> jt_expression.

Scheme Equality for jt_expression.

#[deprecated(since="2026-11-3", note="Use jt_size instead.")]
Fixpoint jt_depth (t : jt_expression) : nat :=
  match t with
  | JEmpty => 0
  | JNode l r =>
    (maxn (jt_depth l) (jt_depth r)).+1
  | JLeft w =>
    (jt_depth w).+1
  | JRight w =>
(jt_depth w).+1
  end.

#[deprecated(since="2026-09-10", note="Use depth_at_zero_is_empty instead.")]
Lemma depth_at_most_zero_is_empty (x : jt_expression):
  (jt_depth x <= 0) -> x = JEmpty.
Proof.
case x.
  all: try by [].
Qed.

Lemma depth_at_zero_is_empty (x : jt_expression):
  jt_depth x = 0 -> x = JEmpty.
Proof. by case x. Qed.

(* Reflexivity *)
#[deprecated(since="2026-09-10", note="Use eqxx instead.")]
Lemma jt_expression_beq_refl : reflexive jt_expression_beq.
Proof.
  by elim => /= [|xl -> xr ->||].
Qed.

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

Fixpoint jt_reduce (t : jt_expression) : jt_expression :=
  match t with
  | JEmpty => JEmpty
  | JNode a b => 
    match jt_reduce a, jt_reduce b with
    | JLeft x, JRight y =>
      if (x == y) then x
      else JNode (JLeft x) (JRight y)
    | x, y => JNode x y
    end
  | JLeft x =>
    match jt_reduce x with
    | JNode a b => a
    | y => JLeft y
    end
  | JRight x =>
    match jt_reduce x with
    | JNode a b => b
    | y => JRight y
    end
  end.

#[deprecated(since="2026-11-29", note="Use jt_reduce instead.")]
Notation jt_reduce_exp := jt_reduce (only parsing).

Fixpoint jt_reduced (t: jt_expression): bool :=
  match t with
  | JEmpty => true
  | JNode l r =>
    (jt_reduced l) &&
    (jt_reduced r) &&
    match l, r with
    | JLeft l', JRight r' => l' != r'
    | _, _ => true
    end
  | JLeft w => 
    (jt_reduced w) &&
    match w with
    | JNode _ _ => false
    | _ => true
    end
  | JRight w => 
    (jt_reduced w) &&
    match w with
    | JNode _ _ => false
    | _ => true
    end
  end.

Lemma jt_reduced_reduceE: forall (t: jt_expression),
  jt_reduced t -> jt_reduce t = t.
Proof.
  elim =>
    [//
    |/= l IHl r IHr /andP [/andP [Hl Hr]]
    |w IHw /= /andP [Hw]
    |w IHw /= /andP [Hw]].
  - rewrite IHl // IHr //.
    move: Hl Hr {IHl IHr}.
    case: l => [//|//|/= l|//];
    case: r => [//|//|//|r /= _ _];
    by case: ifP => [//|//].
  - rewrite IHw //.
    move: Hw {IHw}.
    by case: w => [//|//|//|//].
  - rewrite IHw //.
    move: Hw {IHw}.
    by case: w => [//|//|//|//].
Qed.

(* NOTE: We introduce a single step reduction to simplify 
   reasoning about jt_reduce. In particular, unlike jt_reduce,
   jt_reduce step does not perform a `match` on `jt_reduce x`,
   which means that in proofs we do not need to perform
   casework or induction on `jt_reduce x`, which is less
   bureaucracy to keep track of. *)
Fixpoint jt_reduce_step (t: jt_expression): jt_expression :=
  match t with
  | JEmpty => JEmpty
  | JNode l r => 
    if jt_reduced l then
      if jt_reduced r then
        if l is JLeft l' then
          if r is JRight r' then
            if l' == r' then l'
            else t
          else t
        else t
      else JNode l (jt_reduce_step r)
    else JNode (jt_reduce_step l) r
  | JLeft w =>
    if jt_reduced w then
      if w is JNode l _ then l
      else t
    else JLeft (jt_reduce_step w)
  | JRight w =>
    if jt_reduced w then
      if w is JNode _ r then r
      else t
    else JRight (jt_reduce_step w)
  end.

Lemma jt_reduced_reduce_stepE: forall (t: jt_expression),
  jt_reduced t -> jt_reduce_step t = t.
Proof.
  case => [//|/= l r /andP [/andP [-> ->]]|/= w|/= w].
  - case: l => [//|//|l|//].
    case: r => [//|//|//|r].
    by case: ifP => [//|//].
  - move => /andP [->].
    by case: w => [//|//|//|//].
  - move => /andP [->].
    by case: w => [//|//|//|//].
Qed.

Lemma jt_reduceE: forall (t: jt_expression),
  jt_reduce t = jt_reduce (jt_reduce_step t).
Proof.
  elim => [//|l IHl r IHr /=|w IHw /=|w IHw /=].
  - case: ifP => [Hl|/=];
      last by rewrite -IHl.
    case: ifP => [Hr|/=];
      last by rewrite -IHr.
    rewrite !jt_reduced_reduceE //.
    + case: l {IHl Hl} => [//|//||//].
      by case: r {IHr Hr} => [//|//|//|//].
    + case: l Hl Hr {IHl IHr} =>
        [_ /= -> //|ll lr /= -> -> //|l /=|l /= -> -> //].
      case: r => [/= -> //|rl rr /= -> -> //|r /= -> -> //|r /=].
      by case: ifP => [_ /andP [//]|/= -> -> -> //].
  - case: ifP => [Hw|/=];
      last by rewrite IHw.
    rewrite !jt_reduced_reduceE //;
      first by case: w {IHw Hw} => [//|//|//|//].
    by case: w Hw {IHw} =>
      [//|/= l r /andP [/andP [//]]|/= w -> //|/= w -> //].
  - case: ifP => [Hw|/=];
      last by rewrite IHw.
    rewrite !jt_reduced_reduceE //;
      first by case: w {IHw Hw} => [//|//|//|//].
    by case: w Hw {IHw} =>
      [//|/= l r /andP [/andP [//]]|/= w -> //|/= w -> //].
Qed.


(* NOTE: we are using size instead of depth because depth
   can stay the same even when we perform a non-trivial reduction
   (e.g. if the reduction happens in one branch of a JNode, but
   not the other)
   Size on the other hand always decreases, which is what we
   prove in jt_reduce_step_size. *)
Fixpoint jt_size (t: jt_expression): nat :=
  match t with
  | JEmpty => 0
  | JNode l r => (jt_size l + jt_size r).+1
  | JLeft w => (jt_size w).+1
  | JRight w => (jt_size w).+1
  end.

Lemma jt_size_ind: forall (P: jt_expression -> Prop),
  (forall t,
    (forall t', jt_size t' < jt_size t -> P t') -> P t) ->
  forall t, P t.
Proof.
  move => P IH t.
  set n := jt_size t.
  have: (jt_size t = n) => [//|].
  move: n => n.
  elim/ltn_ind: n t => n IH' t Ht.
  apply IH; rewrite Ht => t' Ht'.
  by apply IH' with (jt_size t').
Qed.

Lemma jt_reduce_step_size: forall (t : jt_expression),
  jt_reduced t = false -> jt_size (jt_reduce_step t) < jt_size t.
Proof.
  elim => [//|l IHl r IHr|w IHw|w IHw] /=.
  - case: ifP => [|/IHl /= Hl _];
      last by lia.
    case: ifP => [/= _ _|/IHr /= Hr _ _];
      last by lia.
    case: l {IHl} => [//|//|l|//].
    case: r {IHr} => [//|//|//|r /negP /negP -> /=].
    by lia.
  - case: ifP => [/= _|/IHw /= Hw _];
      last by lia.
    case: w {IHw} => [//|l r _ /=|//|//].
    by lia.
  - case: ifP => [/= _|/IHw /= Hw _];
      last by lia.
    case: w {IHw} => [//|l r _ /=|//|//].
    by lia.
Qed.

(* NOTE: Now we use the full power of size induction and the
   one step reduction function to effectively lift the proof of 
   jt_reduce_step_size to jt_reduce. *)
Lemma jt_reduce_size: forall (t : jt_expression),
  jt_reduced t = false -> jt_size (jt_reduce t) < jt_size t.
Proof.
  elim/jt_size_ind => t IH /jt_reduce_step_size.
  rewrite jt_reduceE.
  set t' := jt_reduce_step t => Hsize.
  case Ht: (jt_reduced t');
    first by rewrite jt_reduced_reduceE.
  move: (IH t' Hsize Ht).
  by lia.
Qed.


Lemma jt_reducedP: forall (t: jt_expression),
  reflect (jt_reduce t = t) (jt_reduced t).
Proof.
  move => t; apply (iffP idP) => [|Ht];
    first by exact: jt_reduced_reduceE.
  case H: (jt_reduced t) => [//|].
  move: (jt_reduce_size H).
  by rewrite Ht ltnn.
Qed.

#[deprecated(
  since="2026-11-29",
  note="Use jt_reduce_size instead.")]
Notation reducing_reduces_depth := jt_reduce_size
  (only parsing).

#[deprecated(
  since="2026-11-29",
  note="Use jt_reduced instead.")]
Notation is_reduced := jt_reduced
  (only parsing).

Lemma jt_reduce_reduced: forall t,
  jt_reduced (jt_reduce t).
Proof.
  elim/jt_size_ind => t IH.
  case Ht: (jt_reduced t);
    first by rewrite jt_reduced_reduceE.
  rewrite jt_reduceE.
  set t' := jt_reduce_step t.
  case Ht': (jt_reduced t');
    first by rewrite jt_reduced_reduceE.
  by apply /IH /jt_reduce_step_size.
Qed.

Lemma jt_reduce_nlre: forall (t: jt_expression),
  jt_reduce (JNode (JLeft t) (JRight t)) = jt_reduce t.
Proof.
  move => t /=.
  set t' := jt_reduce t.
  have: jt_reduced t';
    first by apply jt_reduce_reduced.
  case: t' => [//|l r /=|w /=|w /=].
  - case: l => [//|//|l|//].
    case: r => [//|//|//|r].
    case: ifP => [/=|//].
    by rewrite andbF.
  - case: w => [//|l r|w|w]; by rewrite eq_refl.
  - case: w => [//|l r|w|w]; by rewrite eq_refl.
Qed.

Lemma jt_reduce_ln: forall (l r: jt_expression),
  jt_reduce (JLeft (JNode l r)) = jt_reduce l.
Proof.
  move => l r /=.
  set l' := jt_reduce l.
  have: jt_reduced l';
    first by apply jt_reduce_reduced.
  set r' := jt_reduce r.
  have: jt_reduced r';
    first by apply jt_reduce_reduced.
  case: l' => [//|//|l'|//].
  case: r' => [//|//|//|r'].
  case: ifP => [_ _|//].
  case: l' => [//|/= ll lr|//|//].
  by rewrite !andbF.
Qed.

Lemma jt_reduce_rn: forall (l r: jt_expression),
  jt_reduce (JRight (JNode l r)) = jt_reduce r.
Proof.
  move => l r /=.
  set l' := jt_reduce l.
  have: jt_reduced l';
    first by apply jt_reduce_reduced.
  set r' := jt_reduce r.
  have: jt_reduced r';
    first by apply jt_reduce_reduced.
  case: l' => [//|//|l'|//].
  case: r' => [//|//|//|r'].
  case: ifP => [/eqP ->|//].
  case: r' => [//|/= rl rr|//|//].
  by rewrite !andbF.
Qed.

#[deprecated(
  since="2026-11-29",
  note="Use jt_reduce_reduced instead.")]
Notation jt_reduction_is_reduced := jt_reduce_reduced
  (only parsing).

Lemma jt_reduce_idem: forall t,
  jt_reduce (jt_reduce t) = jt_reduce t.
Proof.
  move => t;
  rewrite jt_reduced_reduceE => [//|].
  by apply jt_reduce_reduced.
Qed.

#[deprecated(
  since="2026-11-29",
  note="Use jt_reduce_size instead.")]
Notation jt_reduction_is_idempotent := jt_reduce_idem
  (only parsing).
    

#[deprecated(
  since="2026-11-29",
  note="Use jt_reduce_size instead.")]
Notation jt_reduce_of_reduced := jt_reduced_reduceE
  (only parsing).

(*  We now endeavour to define equivalence of jt_expression's,
  i.e. the equivalence in the Jonsson-Tarski variety, which
  is defined as the variety satisfying the equations
    
    JTNode (JLeft x) (JRight x) = x
    JLeft (JNode x y) = x
    JRight (JNode x y) = y

  To define it properly, we will first define the "single step"
  equivalence as an inductive relation, which holds precisely when
  one of the equations above holds (where the direction matters).
  
  We use an Inductive to make each equation parametric and
  give each of the names. *)
Inductive is_jt_equiv_step: relation jt_expression :=
| is_jt_equiv_nlre (t: jt_expression):
    is_jt_equiv_step (JNode (JLeft t) (JRight t)) t
| is_jt_equiv_ln (l r: jt_expression):
    is_jt_equiv_step (JLeft (JNode l r)) l
| is_jt_equiv_rn (l r: jt_expression):
    is_jt_equiv_step (JRight (JNode l r)) r.

Lemma is_jt_equiv_step_size: forall (x y: jt_expression),
  is_jt_equiv_step y x -> jt_size x < jt_size y.
Proof.
  move => x y [t|l r|l r] /=; by lia.
Qed.

(* We need to close the step equality by application of
   operations, so that, if we rewrite by a step inside
   of a larger expression, then this is also
   considered equivalent.
   
   We do this in a generic fashion for any relation on
   jt_expression's. *)

Section JonssonTarskiOperationClosure.
Variable (relat: relation jt_expression).
Implicit Types (l r w: jt_expression).

Inductive clos_jt_ops:
  relation jt_expression :=
| clos_jt_step w w':
  relat w w' -> clos_jt_ops w w'
| clos_jt_nodel l l' (Hll: clos_jt_ops l l') r:
  clos_jt_ops (JNode l r) (JNode l' r)
| clos_jt_noder l r r' (Hrr: clos_jt_ops r r'):
  clos_jt_ops (JNode l r) (JNode l r')
| clos_jt_left w w':
  clos_jt_ops w w' -> clos_jt_ops (JLeft w) (JLeft w')
| clos_jt_right w w':
  clos_jt_ops w w' -> clos_jt_ops (JRight w) (JRight w').
End JonssonTarskiOperationClosure.

(* The equivalence is now just the equivalence closure of
   the operations closure of the the single step equivalence. *)
Definition is_jt_equiv: relation jt_expression :=
  clos_refl_sym_trans jt_expression (clos_jt_ops is_jt_equiv_step).

(* TODO: Is this an ok notation? *)
Local Notation "x \approx y" := (is_jt_equiv x y)
  (at level 70, no associativity, only parsing).
Local Notation "x ≈ y" := (x \approx y)
  (at level 70, no associativity, only printing).

(* Boilerplate to get reflexivity etc. to work with is_jt_equiv. *)
Instance JTEquivReflexivity : Reflexive is_jt_equiv.
Proof. by apply clos_rst_is_equiv. Qed.
Instance JTEquivSymmetry : Symmetric is_jt_equiv.
Proof. by apply clos_rst_is_equiv. Qed.
Instance JTEquivTransitivity : Transitive is_jt_equiv.
Proof. by apply clos_rst_is_equiv. Qed.
Instance JTEquivEquivalence : Equivalence is_jt_equiv := {}.

(* Adding hints to make certain things automatically
   get solved. *)
Hint Resolve JTEquivReflexivity JTEquivSymmetry : core.
  

(* We now prove that the equivalence relation is preserved
   by the Jonsson-Tarski operations, which will allow us to
   rewrite by it inside of the operations. 

   This is essentially saying that closing under the operations
   twice does not generate new equivalences. *)
Global Instance: Proper
  (is_jt_equiv ==> is_jt_equiv ==> is_jt_equiv) JNode.
Proof.
  move => l l'; elim =>
    [{}l {}l' Hl r r'
    |{}l r r'
    |{}l {}l' _ H r r' Hr
    |{}l {}l' l'' _ H _ H' r r' Hr].
  - elim =>
    [{}r {}r' Hr|{}r|{}r {}r' Hr Hr'|{}r {}r' r'' _ H _ H'].
    + transitivity (JNode l' r);
        first by apply /rst_step /clos_jt_nodel.
      by apply /rst_step /clos_jt_noder.
    + by apply /rst_step /clos_jt_nodel.
    + transitivity (JNode l' r');
        first by apply /rst_step /clos_jt_nodel.
      transitivity (JNode l r);
        last by apply /rst_step /clos_jt_nodel.
      by symmetry.
    + transitivity (JNode l' r') => [//|].
      transitivity (JNode l r') => [|//].
      symmetry.
      by apply /rst_step /clos_jt_nodel.
  - elim =>
      [{}r {}r' Hrr|//|{}r {}r' _ -> //|{}r {}r' {}r'' _ -> //].
    by apply /rst_step /clos_jt_noder.
  - by symmetry; apply H; symmetry.
  - transitivity (JNode l' r);
      first by apply H.
    by apply H'.
Qed.

Global Instance: Proper (is_jt_equiv ==> is_jt_equiv) JLeft.
Proof.
  move => w w'; elim =>
    [{}w {}w' Hw|//|{}w {}w' _ -> //|{}w {}w' w'' _ -> //].
  by apply /rst_step /clos_jt_left.
Qed.

Global Instance: Proper (is_jt_equiv ==> is_jt_equiv) JRight.
Proof.
  move => w w'; elim =>
    [{}w {}w' Hw|//|{}w {}w' _ -> //|{}w {}w' w'' _ -> //].
  by apply /rst_step /clos_jt_right.
Qed.

(* Prove equivalence is preserved under our reduction.
   Same as always, we prove it holds for the single step reduction,
   then do a size induction to prove it for full reduction. *)
Lemma is_jt_equiv_reduce_step: forall (t: jt_expression),
  jt_reduce_step t \approx t.
Proof.
  elim => [//|l IHl r IHr /=|w IHw /=|w IHw /=].
  - case: ifP => [|_];
      (* Can only do these rewrites because we registered
         JNode as proper above. *)
      last by rewrite IHl.
    case: ifP => [|_];
      last by rewrite IHr.
    case: l {IHl} => [//|//|l|//].
    case: r {IHr} => [//|//|//|r _ _].
    case: ifP => [/eqP ->|//].
    symmetry.
    apply /rst_step /clos_jt_step /is_jt_equiv_nlre.
  - case: ifP => [|_];
      last by rewrite IHw.
    case: w {IHw} => [//|l r _|//|//].
    symmetry.
    apply /rst_step /clos_jt_step /is_jt_equiv_ln.
  - case: ifP => [|_];
      last by rewrite IHw.
    case: w {IHw} => [//|l r _|//|//].
    symmetry.
    apply /rst_step /clos_jt_step /is_jt_equiv_rn.
Qed.

Lemma is_jt_equiv_reduce: forall (t: jt_expression),
  jt_reduce t \approx t.
Proof.
  elim/jt_size_ind => t IH.
  case Ht: (jt_reduced t);
    first by rewrite jt_reduced_reduceE.
  rewrite jt_reduceE -{2}[t]is_jt_equiv_reduce_step.
  set t' := jt_reduce_step t.
  by apply /IH /jt_reduce_step_size.
Qed.

(* Now we show a decidable version of the above predicate. *)
Definition jt_equiv (x y: jt_expression): bool :=
  (jt_reduce x) == (jt_reduce y).

(* TODO: notations ok? *)
Local Notation "x \equiv y" := (jt_equiv x y)
  (at level 70, no associativity, only parsing).
Local Notation "x ≈≈ y" := (x \equiv y)
  (at level 70, no associativity, only printing).

(* And prove it is correct via reflection. *)
Lemma jt_equivP: forall (x y: jt_expression),
  reflect (x \approx y) (x \equiv y).
Proof.
  move => x y; apply (iffP eqP) => [Hxy|];
    first by rewrite
      -[x]is_jt_equiv_reduce -[y]is_jt_equiv_reduce Hxy.
  elim => [{}x {}y|//|//|{}x {}y z _ -> //].
  elim => [w w'|l l' _ Hll r|l r r' _ Hr|w w' _ Hw|w w' _ Hw].
  - case => [t|l r|l r].
    + by rewrite jt_reduce_nlre.
    + by rewrite jt_reduce_ln.
    + by rewrite jt_reduce_rn.
  - by rewrite /= Hll.
  - by rewrite /= Hr.
  - by rewrite /= Hw.
  - by rewrite /= Hw.
Qed.


(* NOTE: Rocq records are the same as the usual dependent 
   pairs, but they additionally allow us to name the fields. *)
Record jt_elt := JElt {
  jt_elt_exp :> jt_expression;
  _: jt_reduced jt_elt_exp
}.

(* NOTE: The following definitions make the subtype slightly
   nicer to use, and copies equality from the base type. *)
(* NOTE: The warning here can be safely ignored. *)
HB.instance Definition _ := [isSub for jt_elt_exp].
HB.instance Definition _ := [Equality of jt_elt by <:].

#[deprecated(since="2026-09-10", note="Use jt_elt instead.")]
Notation jt_reduced_elt := jt_elt (only parsing).

(* Notations to make Jonsson-Tarski elements easier to specify. *)
Notation "'[JT' 'of' t 'by' H ']'" := (@JElt t H)
  (format "[JT  of  t  by  H ]").

Notation "'[JT' 'of' t ']'" := ([JT of t by is_true_true])
  (format "[JT  of  t ]").

Notation "'[JT' 'by' H ']'" := (JElt H)
  (format "[JT  by  H ]").

Definition jt_pi (t: jt_expression): jt_elt :=
  [JT of (jt_reduce t) by (jt_reduce_reduced t)].

(* NOTE: The following would make jt_pi a coercion, so that
   any jt_expression would automatically get converted to a
   jt_elt in an appropriate context by applying jt_pi.
   We don't do this, however, since the round-trip of
   jt_elt -> jt_expression -> jt_elt is not necessarily the
   identity map (since we might change the underlying
   representative), and this can cause issues later. *)
(*Coercion jt_pi: jt_expression >-> jt_elt.*)

#[deprecated(since="2026-09-10", note="Use \val instead.")]
Definition jt_repr (x: jt_elt) := \val x.


(* NOTE: Lets skip formally making jt_elt a quotient of
   jt_expression for now. It should be ok for us to
   use this fact implicitly for now. *)
(*HB.instance Definition _ := isQuotient.Build jt_expression jt_elt jt_reprK.*)

(* NOTE: Even though we defined jt_elt to be the type which
   will represent elements of the Jonsson-Tarski algebra,
   it is often nicer to work with jt_expression's in functions,
   and then prove lemmas assuming the input to the function
   is a jt_elt.

   The reason for this is that otherwise, our function can
   implicitly depend on the proof that the jt_expression belongs
   to jt_elt. Of course because of bool_irrelevance, all such
   proofs are equal, but this is nevertheless a bit of a
   pain to deal with.

   So, to define functions on jt_elt's, we will
   first define them on jt_expression's, prove that these functions
   play nice with reduction, and then define the analogous
   jt_elt's function and make it Canonical (which should allow
   Rocq to infer things are jt_elts automatically).
   *)

(* We start by defining Jonsson-Tarski endomorphisms.
   We use the hierarchy builder, since it allows us to
   use unified names for the preservation
   properties of the morphism. *)

HB.mixin Record isJonssonTarskiEndomorphism
  (f: jt_expression -> jt_expression) := {

  jt_nodefM: forall l r, f (JNode l r) \approx JNode (f l) (f r);
  jt_leftfM: forall w, f (JLeft w) \approx JLeft (f w);
  jt_rightfM: forall w, f (JRight w) \approx JRight (f w);
}.

#[short(type="jt_endo")]
HB.structure Definition JTEndo :=
  { f of isJonssonTarskiEndomorphism f }.

(* NOTE: The following will allow us to do rewrite inside of
   an application of f when we know two expressions are
   equivalent (and the results will be equivalent). *)
Section ProperEndo.
Variables (f g: jt_endo).

Lemma jt_endo_reduce_step: forall (t: jt_expression),
  f (jt_reduce_step t) \approx f t.
Proof.
  elim => [/=|l IHl r IHr /=|w Hw /=|w Hw /=];
    first by reflexivity.
  - case: ifP => [|_ /=];
      last by rewrite !jt_nodefM IHl; reflexivity.
    case: ifP => [|_ /=];
      last by rewrite !jt_nodefM IHr; reflexivity.
    case: l {IHl} => [//|//|l|//];
      try by reflexivity.
    case: r {IHr} => [//|//|//|r];
      try by reflexivity.
    case: ifP => [/eqP -> _ _|];
      last by reflexivity.
    rewrite jt_nodefM jt_leftfM jt_rightfM.
    apply /jt_equivP /eqP.
    by rewrite jt_reduce_nlre.
  - case: ifP => [|_ /=];
      last by rewrite !jt_leftfM Hw; reflexivity.
    case: w {Hw} => [//|l r _|//|//];
      try by reflexivity.
    rewrite jt_leftfM jt_nodefM.
    apply /jt_equivP /eqP.
    by rewrite jt_reduce_ln.
  - case: ifP => [|_ /=];
      last by rewrite !jt_rightfM Hw; reflexivity.
    case: w {Hw} => [//|l r _|//|//];
      try by reflexivity.
    rewrite jt_rightfM jt_nodefM.
    apply /jt_equivP /eqP.
    by rewrite jt_reduce_rn.
Qed.

Lemma jt_endo_reduce: forall (t: jt_expression),
  f (jt_reduce t) \approx f t.
Proof.
  elim/jt_size_ind => t IH.
  case Ht: (jt_reduced t);
    first by rewrite jt_reduced_reduceE //; reflexivity.
  rewrite jt_reduceE -[f t]jt_endo_reduce_step.
  set t' := jt_reduce_step t.
  by apply /IH /jt_reduce_step_size.
Qed.
  
Global Instance: Proper (is_jt_equiv ==> is_jt_equiv) f.
Proof.
  move => x y /jt_equivP /eqP Hxy.
  rewrite -jt_endo_reduce -[f y]jt_endo_reduce Hxy.
  by reflexivity.
Qed.

Lemma jt_endo_comp: isJonssonTarskiEndomorphism (f \o g).
Proof.
  split => [l r|w|w].
  - by rewrite /(_ \o _) !jt_nodefM; reflexivity.
  - by rewrite /(_ \o _) !jt_leftfM; reflexivity.
  - by rewrite /(_ \o _) !jt_rightfM; reflexivity.
Qed.

(* Compositions should now automatically recognize they are
   endomorphisms. *)
HB.instance Definition _ := jt_endo_comp.

End ProperEndo.

(* NOTE: For endomorphisms, I think defining them on jt_expression
   only is ok. At least mathematically, the algebra
   endomorphisms are defined by lifting a map from
   generators to algebra terms in the obvious manner.
   Notably, this notion does not depend at all on any
   variety equations that might hold in the algebra.

   We can always compose an endomorphism with the projection
   jt_pi to get a map jt_elt -> jt_elt (we dont need to
   precompose because jt_elt's get coerced to jt_expression's
   automatically). *)

(* And now for automorphisms. We will define them
   as endomorphisms admitting an inverse endomorphism.

   The definition below is slightly redundant, since
   we require the endomorphism properties for jt_inv directly
   in the definition. We do this instead of requiring
   (jt_inv: jt_endo), as the latter introduces some issues in
   the hierarchy built by the hierarchy builder.

   We will later define an equivalent mixin that allows us
   to have (jt_inv: jt_endo) directly.
*)

HB.mixin Record isJonssonTarskiAutomorphism
  (f: jt_expression -> jt_expression) &
    isJonssonTarskiEndomorphism f := {
  jt_inv: jt_expression -> jt_expression;
  jt_nodeVM: forall l r,
    jt_inv (JNode l r) \approx JNode (jt_inv l) (jt_inv r);
  jt_leftVM: forall w,
    jt_inv (JLeft w) \approx JLeft (jt_inv w);
  jt_rightVM: forall w,
    jt_inv (JRight w) \approx JRight (jt_inv w);
  jt_compVf: forall w, jt_inv (f w) \approx w;
  jt_compfV: forall w, f (jt_inv w) \approx w;
}.

#[short(type="jt_auto")]
HB.structure Definition JTAuto :=
  { f of isJonssonTarskiAutomorphism f & 
    isJonssonTarskiEndomorphism f}.

Notation "f '^-1'" := (@jt_inv f)
  (format "f ^-1").

Section AutomorphismInverse.
Variable (f: jt_auto).

HB.instance Definition _ :=
  @isJonssonTarskiEndomorphism.Build
    (f^-1) (@jt_nodeVM f) (@jt_leftVM f) (@jt_rightVM f).

(* The inverse of an inverse has an inverse. *)
HB.instance Definition _ :=
  @isJonssonTarskiAutomorphism.Build
    (f^-1) f
    (@jt_nodefM f) (@jt_leftfM f) (@jt_rightfM f)
    (@jt_compfV f) (@jt_compVf f).

Lemma jt_invK: (f^-1)^-1 = f.
Proof. done. Qed.
End AutomorphismInverse.

(* Here we define an equivalent mixin which starts with an
   already existing endomorphism. We show below that it
   defines a valid automorphism. In practice, this is likely
   the version we want to use most often. *)
HB.factory Record isJonssonTarskiAutomorphismWithEndoInverse
  (f: jt_expression -> jt_expression) &
    isJonssonTarskiEndomorphism f := {
  jt_inv_endo: jt_endo;
  jt_compVf_endo: forall w, jt_inv_endo (f w) \approx w;
  jt_compfV_endo: forall w, f (jt_inv_endo w) \approx w;
}.

HB.builders Context f &
  isJonssonTarskiAutomorphismWithEndoInverse f.

Lemma jt_auto_with_endo_auto: isJonssonTarskiAutomorphism f.
Proof.
  split with jt_inv_endo => [l r|w|w|w|w].
  - by rewrite !jt_nodefM.
  - by rewrite !jt_leftfM.
  - by rewrite !jt_rightfM.
  - by rewrite jt_compVf_endo.
  - by rewrite jt_compfV_endo.
Qed.

HB.instance Definition _ := jt_auto_with_endo_auto.

HB.end.

Section JonssonTarskiAutoTheory.
Variables (f g: jt_auto).

Lemma jt_auto_inj: forall x y,
  f x \approx f y -> x \approx y.
Proof.
  move => x y Hxy.
  by rewrite -[x](@jt_compVf f) -[y](@jt_compVf f) Hxy.
Qed.

Lemma jt_auto_comp:
  isJonssonTarskiAutomorphismWithEndoInverse (f \o g).
Proof.
  split with (g^-1 \o f^-1) => [w|w] /=;
    first by rewrite !jt_compVf.
  by rewrite !jt_compfV.
Qed.

HB.instance Definition _ := jt_auto_comp.

End JonssonTarskiAutoTheory.

(* We now prove that every endomorphism is uniquely determined
   by the image of the root JEmpty under the endomorphism.
   
   This will allow us to get a computational version of the
   (a-priori) non-computional endomorphism monoid of
   the Jonsson-Tarski algebra. *)

(* Endomorphisms coincide if all their values coincide
   (as elements of the Jonsson-Tarski algebra) *)
Definition is_jt_endo_equiv (f g: jt_endo): Prop :=
  (forall x, f x \approx g x).

(* Computational version: just look at image of JEmpty. *)
Definition jt_endo_equiv (f g: jt_endo): bool :=
  f JEmpty \equiv g JEmpty.

(* TODO: notations ok? *)
Local Notation "x \funapprox y" := (is_jt_endo_equiv x y)
  (at level 70, no associativity, only parsing).
Local Notation "x ≈i y" := (x \funapprox y)
  (at level 70, no associativity, only printing).
Local Notation "x \funequiv y" := (jt_endo_equiv x y)
  (at level 70, no associativity, only parsing).
Local Notation "x ≈≈i y" := (x \funequiv y)
  (at level 70, no associativity, only printing).

Lemma jt_endo_equivP: forall (f g: jt_endo),
  reflect (f \funapprox g) (f \funequiv g).
Proof.
  move => f g; apply (iffP idP) => [/jt_equivP Hfg|H];
    last by apply /jt_equivP; rewrite H.
  elim => [//|l IHl r IHr|w IHw|w IHw].
  - by rewrite !jt_nodefM IHl IHr.
  - by rewrite !jt_leftfM IHw.
  - by rewrite !jt_rightfM IHw.
Qed.

(* Now we can define the unique endomorphism generated by
   a particular *)

Section EndoOfExpr.
Variable (t: jt_expression).

Fixpoint jt_endo_of_expr (x: jt_expression): jt_expression :=
  match x with
  | JEmpty => t
  | JNode l r => JNode (jt_endo_of_expr l) (jt_endo_of_expr r)
  | JLeft w => JLeft (jt_endo_of_expr w)
  | JRight w => JRight (jt_endo_of_expr w)
  end.

(* Behold the power computation. *)
Lemma jt_endo_of_expr_endo:
  isJonssonTarskiEndomorphism jt_endo_of_expr.
Proof. by split. Qed.

HB.instance Definition _ := jt_endo_of_expr_endo.

End EndoOfExpr.

(* We prove universality of jt_endo_of_expr, so we need only
   consider endomorphisms of this form to prove properties
   of arbitrary endos. *)
Lemma jt_endo_of_expr_univ: forall (f: jt_endo),
  f \funapprox (jt_endo_of_expr (f JEmpty)).
Proof.
  by move => f; apply /jt_endo_equivP /jt_equivP.
Qed.

(* TODO: define TV by copying jt_elt and interpreting each
   element as an endomorphism via jt_endo_of_expr.

   TODO: connect to codes, tree pairs etc.

   TODO: automorphism condition without explicitly constructing
   tree-pair? ... Probably simplest to just take the code
   made by leaves and check it is a complete prefix
   code (otherwise we essentially need to re-do a lot of
   the stuff we already did). *)
