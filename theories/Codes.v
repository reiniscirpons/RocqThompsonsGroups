Require Import ssreflect ssrbool ssrfun.
From HB Require Import structures.
From mathcomp Require Import
  ssrnat eqtype choice div seq preorder order path
  zify bigop.
From Thompson Require Import PrefixOrder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.PreorderTheory.
Import Order.POrderTheory.

Open Scope order_scope.

(*
  Initially:
    Binary 1-rooted
    F, T, V groups
  Milestone:
    F is finitely generated
*)

(* NOTE(reiniscirpons): binary_word is now defined in
   PrefixOrder.v, where we also give them the prefix order.
   Hence we can now use the following notations:
x <= y <-> x is a prefix of y
   x < y <-> x is a strict prefix of y
   x >=< y <-> x and y are comparable
   x >< y <-> x and y are incomparable
   *)

(* NOTE(reiniscirpons):
   We require a binary_code to be a set. We implement
   this by requiring that a binary code be sorted with
   respect to the lexicographic order on sequences.
   Since we use the non-strict order <=%O below, it
   follows that we actually allow for multisets, which
   may be useful in the future. *)
Definition binary_code (code: seq binary_word) :=
  sorted (<=%O) (code: seq (seqlexi bool)).

(* TODO(reiniscirpons): Explicitly mention prefix codes are finite
   in this development *)
(*Fixpoint prefix_code (code: binary_code): bool :=*)
(*  match code with*)
(*  | nil => true*)
(*  | word::code' =>*)
(*    (all (fun word' => word' >< word) code') &&*)
(*    (prefix_code code')*)
(*  end.*)

Definition prefix_code (code: seq binary_word): bool :=
  binary_code code &&
  pairwise (fun x y => (x >< y)) code.


(* The following lemma establishes that the `prefix_code` function
   coincides with the mathematical definition of a prefix code.
   Note we implement the set condition by requiring that it
   is strictly sorted with respect to the lexicographic order. *)
Lemma prefix_codeP: forall code,
  reflect
    (sorted (<%O: rel (seqlexi bool)) code /\
      (forall (word1 word2: binary_word),
        word1 \in code ->
        word2 \in code ->
        word1 >=< word2 ->
        word1 = word2))
    (prefix_code code).
Proof.
  move => code; apply (iffP idP) => /= [|[]].
  - rewrite /prefix_code =>
      /andP [/sortedP Hsort Hcomp]; split.
    + apply /(sortedP [::]) => i Hi.
      move: (Hsort [::] i Hi).
      rewrite le_eqVlt => /orP [/eqP H|//].
      exfalso.
      enough (Hfalso: nth [::] code i >< nth [::] code i.+1);
        first by move/incomparable_eqF/eqP: Hfalso; rewrite H.
      move/pairwiseP in Hcomp.
      apply Hcomp => [|//|//];
        (* TODO(reiniscirpons): Why does by lia fail here !?*)
      enough (Hi': (i < size code)%N) => [//|].
      by apply ltn_trans with i.+1.
  - elim: code Hcomp {Hsort} => /=
      [//|word code IH /andP [/allP Hcomp /IH {IH} H] word1 word2].
    + rewrite !in_cons => /orP [/eqP ->|H1] /orP [/eqP ->|H2] //.
      * by move: H2 => /Hcomp /negP.
      * by move: H1 => /Hcomp /negP; rewrite comparable_sym.
      * by move => H3; apply H.
  - elim: code => [//|word code IH Hsort Hcomp].
    apply /andP; split.
    + apply /(sortedP [::]) => i Hi.
      rewrite le_eqVlt; apply /orP; right.
      move/sortedP in Hsort.
      by apply Hsort.
    + enough (H: prefix_code code).
      * move/andP: H => /= [_ ->].
        apply /andP; split => [|//].
        apply/allP => x Hx; apply /negP => Hwx.
        enough (Hfalso: word = x).
          move: Hsort; rewrite sorted_pairwise /=;
            last by exact: lt_trans.
          move/andP => [/allP H];
          by move: (H x Hx); rewrite Hfalso ltxx.
        apply Hcomp => [||//];
        rewrite in_cons; apply/orP.
          by left.
          by right.
      * apply IH;
          first by move/(drop_sorted 1): Hsort => /=; rewrite drop0.
        move => word1 word2 H1 H2 H12; apply Hcomp => [||//];
        by rewrite in_cons; apply/orP; right.
Qed.

Definition prepend (letter: bool) (code: seq binary_word):
  seq binary_word :=
    [seq letter::word | word <- code].

Lemma prepend_cons: forall letter word code,
  prepend letter (word::code) =
    (letter::word)::(prepend letter code).
Proof. done. Qed.

Lemma binary_code_prepend: forall letter code,
  binary_code code -> binary_code (prepend letter code).
Proof.
  move => letter; elim =>
    [//|word1 [//|word2 code]] /= IH /andP [H /IH ->].
  by rewrite eqhead_lexiE H.
Qed.

Lemma prefix_code_prepend: forall letter code,
  prefix_code code -> prefix_code (prepend letter code).
Proof.
  move => letter code;
  rewrite /prefix_code => /andP
    [/(binary_code_prepend letter)] -> /=.
  elim: code => [//|word code /= IH /andP [/allP H /IH ->]].
  apply /andP; split => [|//].
  apply /allP => x /mapP [y /H Hy ->].
  by rewrite seqprefix_comparable_cons eq_refl.
Qed.

Lemma prepend_uniq: forall (letter: bool) (code: seq binary_word),
  uniq code -> uniq (prepend letter code).
Proof.
  move => letter; elim => [//|word code IH /= /andP [Hw /IH ->]].
  apply /andP; split => [|//].
  apply /memPn => word' /mapP [word'' Hw'' ->].
  apply /eqP; case => H; rewrite H in Hw''.
  by move/negP: Hw.
Qed.

Lemma binary_code_behead: forall {word code},
  binary_code (word::code) -> binary_code code.
Proof.
  by move => word1 [//|word2 code /= /andP [_ ->]].
Qed.

Lemma binary_code_consE: forall word code,
  binary_code (word::code) =
    (all (<=%O (word: seqlexi bool)) code) && binary_code code.
Proof.
  move => word code; elim: code word => [//|word code /= IH word'].
  rewrite IH /=.
  case Hword: ((word': seqlexi bool) <= word) => [/=|//].
  case Hall: (all (>= (word: seqlexi bool)) code) => /=;
    last by rewrite andbC.
  case: (binary_code code); rewrite andbC //=.
  symmetry.
  move/allP in Hall.
  apply /allP => x /Hall H.
  by apply (le_trans Hword H).
Qed.

Lemma prefix_code_behead: forall word code,
  prefix_code (word::code) -> prefix_code code.
Proof.
  rewrite /prefix_code.
  by move => word code /= /andP
    [/binary_code_behead -> /= /andP [_ ->]].
Qed.

Lemma prefix_code_cons_nil: forall code,
  prefix_code ([::]::code) -> code = [::].
Proof.
  rewrite /prefix_code.
  case => [//|word code] /= /andP [_ /andP [/andP [H _ _]]].
  exfalso.
  by rewrite seqprefix_comparable0s in H.
Qed.

Lemma prefix_code_nil: forall code,
  prefix_code code -> [::] \in code -> code = [:: [::]].
Proof.
  elim => [//|[code _ /prefix_code_cons_nil -> //|a u code IH H]].
  move: (prefix_code_behead H) => /IH {}IH.
  rewrite in_cons => /IH Hfalso.
  exfalso.
  by move: H; rewrite Hfalso.
Qed.

Inductive binary_tree :=
| Empty: binary_tree
| Node: binary_tree -> binary_tree -> binary_tree.

Scheme Equality for binary_tree.

Lemma binary_tree_eqP: forall (tree1 tree2: binary_tree),
  reflect (tree1 = tree2) (binary_tree_beq tree1 tree2).
Proof.
  move => tree1 tree2.
  apply (iffP idP).
  - elim: tree1 tree2 => [ | l Hl r Hr]; case => //.
    by move => l2 r2 /= /andP [] /Hl <- /Hr <-.
  - move => <-; elim: tree1 => [//|l Hl r Hr /=].
    by rewrite Hl Hr. 
Qed.

HB.instance Definition _ :=
  hasDecEq.Build binary_tree binary_tree_eqP.

Fixpoint binary_tree_merge (tree1 tree2: binary_tree): 
  binary_tree :=
    match tree1, tree2 with
    | Node l1 r1, Node l2 r2 =>
      Node (binary_tree_merge l1 l2) (binary_tree_merge r1 r2)
    | Empty, _ => tree2
    | _, Empty => tree1
    end.

Lemma binary_tree_merget0: forall tree,
  binary_tree_merge tree Empty = tree.
Proof. by case. Qed.

Lemma binary_tree_merge0t: forall tree,
  binary_tree_merge Empty tree = tree.
Proof. done. Qed.

Lemma binary_tree_mergeA: associative binary_tree_merge.
Proof.
  elim => [|l Hl r Hr]; case => [|l2 r2]; case => [|l3 r3] //=.
  by rewrite Hr Hl.
Qed.

Lemma binary_tree_mergeC: commutative binary_tree_merge.
Proof.
  elim => [|l Hl r Hr]; case => [|l2 r2] //=.
  by rewrite Hr Hl.
Qed.

Lemma binary_tree_mergeb: idempotent_op binary_tree_merge.
Proof.
  elim => [|l Hl r Hr] //=.
  by rewrite Hr Hl.
Qed.

Definition Leaf := Node Empty Empty.
Definition Caret := Node Leaf Leaf.

Fixpoint linear_tree (word: binary_word): binary_tree :=
  match word with
  | nil => Leaf
  | false::word' => Node (linear_tree word') Empty
  | true::word' => Node Empty (linear_tree word')
  end.

Lemma linear_tree_non_empty: forall word,
  linear_tree word != Empty.
Proof.
  by elim => [//|]; case.
Qed.

Definition add_word
  (word: binary_word) (tree: binary_tree): binary_tree :=
    binary_tree_merge (linear_tree word) tree.

Arguments add_word / _ _.

Lemma add_word0t: forall tree,
  tree != Empty -> add_word [::] tree = tree.
Proof.
  by case.
Qed.

Fixpoint tree_of_code (code: seq binary_word): binary_tree :=
  match code with
  | nil => Empty
  | word::code' => add_word word (tree_of_code code')
  end.

Lemma tree_of_code_cat: forall code1 code2,
  tree_of_code (code1 ++ code2) =
    binary_tree_merge (tree_of_code code1) (tree_of_code code2).
Proof.
  elim => [//|word code1 IH code2 /=].
  by rewrite -binary_tree_mergeA IH.
Qed.

Lemma tree_of_code_prepend: forall letter code,
  tree_of_code (prepend letter code) =
    if code == [::] then
      Empty
    else if letter then
      Node Empty (tree_of_code code)
    else
      Node (tree_of_code code) Empty.
Proof.
  move => letter code; case: ifP => [/eqP -> //|].
  elim: code => [//|word code]; case letter => /=;
  case: code => [_ _ |word' code /= IH _].
    1,3: by rewrite binary_tree_merget0.
  1,2: by rewrite IH.
Qed.

Lemma tree_of_code_empty: forall code,
  reflect (tree_of_code code == Empty) (code == [::]).
Proof.
  case => /= [|word code]; apply (iffP idP) => //.
  case: word => [|[] word] /=;
  by case: (tree_of_code code).
Qed.

Fixpoint code_of_tree (tree: binary_tree): seq binary_word :=
  match tree with
  | Empty => nil
  | Node l r =>
    if (tree == Leaf) then
      [:: [::]]
    else
      (prepend false (code_of_tree l)) ++
      (prepend true (code_of_tree r))
  end.

Lemma code_of_tree_nil: forall (tree: binary_tree),
  reflect (code_of_tree tree == [::]) (tree == Empty).
Proof.
  elim => /= [|l IHl r IHr]; apply (iffP idP) => //.
  case: ifP => [//|].
  case Hl: (code_of_tree l) => [|wl cl //].
  move: Hl => /eqP /IHl /eqP -> /=.
  case Hr: (code_of_tree r) => [|wr cr //].
  by move: Hr => /eqP /IHr /eqP ->.
Qed.

Lemma code_of_tree_linear_tree: forall word,
  code_of_tree (linear_tree word) = [:: word].
Proof.
  elim => [//|[] word /=];
  by case: (linear_tree word) => [//|l r ->].
Qed.

Lemma binary_code_code_of_tree: forall tree,
  binary_code (code_of_tree tree).
Proof.
  elim => [//|l Hl r Hr /=];
  case: ifP => [//|Hleaf].
  move: Hr; case: (code_of_tree r) => [_ /=|word code];
    first by rewrite cats0; apply binary_code_prepend.
  rewrite /binary_code prepend_cons sorted_cat_cons => Hr.
  apply /andP; split.
  - move/sortedP in Hl.
    apply/(sortedP [::]) => i; rewrite !nth_rcons !size_rcons !size_map.
    case: ifP => Hi; case: ifP => Hi' Hi''.
  -- rewrite !(nth_map [::]) => [|//|//].
     by move/(Hl [::] i): Hi'; rewrite eqhead_lexiE.
  -- case: ifP => [_|]; last by lia.
     by rewrite (nth_map [::]).
  -- by lia.
  -- by lia.
  - move: (binary_code_prepend true Hr).
    by rewrite prepend_cons.
Qed.

Lemma prefix_code_code_of_tree: forall tree,
  prefix_code (code_of_tree tree).
Proof.
  move => tree; rewrite /prefix_code binary_code_code_of_tree /=.
  elim: tree => [//|l Hl r Hr /=].
  case: ifP => [//|_].
  rewrite pairwise_cat.
  apply /andP; split;
    first by apply /allrelP => x y /mapP [x' _ ->] /mapP [y' _ ->].
  apply/andP; split; apply/(pairwiseP [::]) => i j;
  rewrite !size_map => Hi Hj Hij; rewrite !(nth_map [::]) => [|//|//];
  rewrite seqprefix_comparable_cons eq_refl /=;
  move/(pairwiseP [::]) in Hl;
  move/(pairwiseP [::]) in Hr.
  - by apply Hl.
  - by apply Hr.
Qed.

Lemma tree_of_codeK: forall tree,
  tree_of_code (code_of_tree tree) = tree.
Proof.
  elim => [//|l Hl r Hr] /=.
  case: ifP => [/eqP [-> ->] //|H /=].
  rewrite tree_of_code_cat !tree_of_code_prepend /=.
  move: Hl Hr H;
  case: ifP => [/eqP -> /= <-|_ ->];
  case: ifP => [/eqP -> /= <-|_ ->] //= _.
  by rewrite binary_tree_merget0.
Qed.

Definition child_code (letter: bool) (code: seq binary_word):
  seq binary_word :=
    [seq word <- code | ohead word == Some letter].

Lemma binary_code_child_code: forall letter code,
  binary_code code -> binary_code (child_code letter code).
Proof.
  move => letter code H.
  rewrite /binary_code sorted_filter => [//||//].
  by exact le_trans.
Qed.

Lemma prefix_code_child_code: forall letter code,
  prefix_code code -> prefix_code (child_code letter code).
Proof.
  move => letter code.
  rewrite /prefix_code => /andP [/binary_code_child_code -> /= H].
  by apply /pairwise_filter.
Qed.

Lemma child_codeK: forall (code: seq (seqlexi bool)),
  prefix_code code ->
  [::] \in code = false ->
  child_code false code ++ child_code true code = code.
Proof.
  move => code Hpref Hnil.
  apply @lt_sorted_eq with (T := seqlexi bool).
  - case Htrue: (child_code false code) => [|lword lcode] /=.
    + by case/prefix_codeP: (prefix_code_child_code true Hpref).
    + rewrite cat_path; apply/andP; split.
      * move: (prefix_code_child_code false Hpref).
        by rewrite Htrue => /prefix_codeP [].
      * rewrite path_min_sorted;
          first by case/prefix_codeP: (prefix_code_child_code true Hpref).
        apply/allP; case => [|[|] l]; rewrite mem_filter // => _.
        move: (mem_last lword lcode).
        set lword' := last lword lcode.
        rewrite -Htrue mem_filter => /andP [].
        by case: lword' => [//|[//|] l'].
  - by case/prefix_codeP: Hpref.
  - move => [|[] l]; rewrite mem_cat !mem_filter // orbC //.
Qed.

Definition behead_seq (code: seq binary_word) :=
  [seq behead x | x <- code].

Lemma behead_seq_emptyE: forall code,
  (behead_seq code == [::]) = (code == [::]).
Proof.
  by move => [//|[//|//]].
Qed.

Lemma child_code_prepend_behead_seq: forall letter code,
  prepend letter (behead_seq (child_code letter code)) =
  child_code letter code.
Proof.
  move => letter.
  elim => [//|[//|letter' word] code IH /=].
  case: ifP => [/eqP [->] /=|_]; by rewrite IH.
Qed.

Lemma binary_code_child_code_behead_seq: forall letter code,
  binary_code code ->
  binary_code (behead_seq (child_code letter code)).
Proof.
  move => letter code; elim: code letter => [//|].
  move =>
    [code IH letter /binary_code_behead /(IH letter) //
    |letter word code IH letter' H /=].
  case: ifP => [/eqP [<-]|_].
  - rewrite [X in binary_code X] /=.
    move: H;
    rewrite !binary_code_consE =>
      /andP [/allP Hall /(IH letter) ->].
    rewrite andbC /=.
    apply/allP => x /mapP [] [|letter'' word''];
    rewrite mem_filter // => /andP [/eqP /= [->] /Hall].
    by rewrite eqhead_lexiE => H ->.
  - by move/binary_code_behead: H => /(IH letter').
Qed.

Lemma prefix_code_child_code_behead_seq: forall letter code,
  prefix_code code ->
  prefix_code (behead_seq (child_code letter code)).
Proof.
  move => letter code /andP
    [/(binary_code_child_code_behead_seq letter)].
  rewrite /prefix_code => -> /=.
  elim: code letter => [//|[|letter word] code IH letter'] /=.
  - case: code IH => [//|word code _ /= /andP [/andP []]].
    by case: word.
  - case: ifP =>
      [/eqP [<-] /= /andP [/allP H /(IH letter) ->]
      |_ /andP [_ /(IH letter')] //].
    rewrite andbC /=.
    apply /allP => x /mapP [] [|letter'' word''];
    rewrite mem_filter // => /andP [/eqP [->] /H] /=.
    by rewrite !/(_ >< _) !/(_ >=< _) !eqhead_seqprefixE => H' ->.
Qed.

Lemma code_of_treeK: forall code,
  prefix_code code ->
  code_of_tree (tree_of_code code) = code.
Proof.
  move => code.
  (* TODO(reiniscirpons): Is there an idiomatic way of doing this? *)
  (* NOTE(reiniscirpons): Yep, and this is the way. *)
  set n := (\max_(w <- code) size w).
  have: (\max_(w <- code) size w <= n)%N => [//|].
  move: n => n.
  elim/ltn_ind: n code => [[_ [//|w code]|n IH code Hn Hpref]].
  - rewrite big_cons; case: w => [_ H|a w /=];
      first by rewrite [[::]::code]prefix_code_nil //.
    set n := (X in maxn _ X); set m := (X in maxn X _) => H.
    move: (leq_maxl m n).
    move/leq_trans => H'.
    by move/H': H.
  - case Hnil: ([::] \in code);
      first by rewrite [code]prefix_code_nil.
    move: Hn.
    rewrite -[code]child_codeK // tree_of_code_cat.
    rewrite -child_code_prepend_behead_seq
            -(child_code_prepend_behead_seq true)
            !tree_of_code_prepend.
    case: ifP => [/eqP ->|]; case: ifP => [/eqP ->|] //=.
    + case: ifP => [/eqP [/eqP /tree_of_code_empty -> //]|_ H].
      rewrite big_map /= => Hn.
      f_equal.
      set t := (X in _ = X).
      apply IH with n => [//||];
        last by apply prefix_code_child_code_behead_seq.
      apply /bigmax_leqP_seq => w Hw _.
      enough ((size w).+1 <= n.+1)%N => [//|].
      move /bigmax_leqP_seq: Hn => {}Hn.
      by apply Hn.
    + case: ifP => [/eqP [/eqP /tree_of_code_empty -> //]|_ H].
      rewrite !cats0 big_map /= => Hn.
      f_equal.
      set t := (X in _ = X).
      apply IH with n => [//||];
        last by apply prefix_code_child_code_behead_seq.
      apply /bigmax_leqP_seq => w Hw _.
      enough ((size w).+1 <= n.+1)%N => [//|].
      move /bigmax_leqP_seq: Hn => {}Hn.
      by apply Hn.
    + case: ifP =>
        [/eqP [/= _ /eqP /tree_of_code_empty ->]//|_ _ _].
      rewrite binary_tree_merget0 big_cat /= big_map /=
          [\max_(i <- prepend _ _) _]big_map /=.
      set Nl := (X in maxn X _).
      set Nr := (X in maxn _ X) => Hn.
      f_equal; f_equal; set t := (X in _ = X).
      * apply IH with n => [//||];
          last by apply prefix_code_child_code_behead_seq.
        apply /bigmax_leqP_seq => w Hw _.
        enough ((size w).+1 <= n.+1)%N => [//|].
        move: (leq_maxl Nl Nr) => /leq_trans H.
        move: Hn => /H /bigmax_leqP_seq {}Hn.
        by apply Hn.
      * apply IH with n => [//||];
          last by apply prefix_code_child_code_behead_seq.
        apply /bigmax_leqP_seq => w Hw _.
        enough ((size w).+1 <= n.+1)%N => [//|].
        move: (leq_maxr Nl Nr) => /leq_trans H.
        move: Hn => /H /bigmax_leqP_seq {}Hn.
        by apply Hn.
Qed.

Fixpoint any_leaf (tree: binary_tree): binary_word :=
  match tree with
  | Empty => [::]
  | Node l r =>
    if l == Empty then
      if r == Empty then [::]
      else true::(any_leaf r)
    else false::(any_leaf l)
  end.

Lemma any_leafP: forall (tree: binary_tree),
  reflect (tree != Empty) (any_leaf tree \in code_of_tree tree).
Proof.
  move => tree. apply (iffP idP); elim: tree =>
    [//|// l Hl r Hr _ /=].
  case: ifP => [/eqP -> /=|];
    first case: ifP => [/eqP -> //|].
  - case: ifP => [/eqP [-> //]|_ /negP /negP /Hr H].
    apply /mapP;
    by exists (any_leaf r).
  - case: ifP => [/eqP [-> //]|_ /negP /negP /Hl H].
    rewrite mem_cat; apply /orP; left.
    apply /mapP;
    by exists (any_leaf l).
Qed.

Fixpoint follow_word
  (tree: binary_tree) (word: binary_word): binary_word :=
  match tree, word with
  | Empty, _ => [::]
  | _, [::] => any_leaf tree
  | Node l _, false::word' =>
    if l == Empty then [::]
    else false::(follow_word l word')
  | Node _ r, true::word' =>
    if r == Empty then [::]
    else true::(follow_word r word')
  end.

Lemma follow_word_comparable:
  forall (tree: binary_tree) (word: binary_word),
  tree != Empty -> follow_word tree word >=< word.
Proof.
  move => t w.
  elim: w t => [t _|a w IH [//|l r _ /=]];
    first by rewrite seqprefix_comparables0.
  case: a; case: ifP => [//|/negP /negP /IH];
  by rewrite seqprefix_comparable_cons => ->.
Qed.

Fixpoint complete_tree (tree: binary_tree): bool :=
  match tree with
  | Empty => false
  | Node l r =>
    ((l == Empty) && (r == Empty)) ||
    (complete_tree l && complete_tree r)
  end.

Lemma complete_tree_binary_tree_merge: forall (l r: binary_tree),
  complete_tree l ->
  complete_tree r ->
  complete_tree (binary_tree_merge l r).
Proof.
  elim => [//|ll IHll lr IHlr [//|rl rr /=]].
  move => /orP
    [/andP [/eqP -> /eqP -> //]
    |/andP [Hll Hlr]].
  move => /orP [/andP [/eqP -> /eqP ->]|/andP [Hrl Hrr]];
    first by rewrite !binary_tree_merget0 Hll Hlr /= orbT.
  apply /orP; right.
  by rewrite IHll // IHlr //.
Qed.

Lemma follow_word_mem_complete: forall 
  (tree: binary_tree) (w: binary_word),
  complete_tree tree -> follow_word tree w \in code_of_tree tree.
Proof.
  elim => [//|l IHl r IHr w /= /orP [/andP [/eqP -> /eqP ->]|]];
    first by case: w => [//|[|] w //].
  move => /andP [].
  case: ifP => [/eqP -> //| Hl].
  case: ifP => [/eqP [-> //]|Hlr].
  case: w => [_ _|[|]w].
  - rewrite mem_cat; apply /orP; left; apply /mapP;
    exists (any_leaf l) => [|//];
    by apply /any_leafP; rewrite Hl.
  - case: ifP => [/eqP -> //|Hr _ /IHr IH].
    rewrite mem_cat; apply /orP; right.
    by apply/mapP; exists (follow_word r w).
  - move => /IHl IH _; rewrite mem_cat; apply /orP; left.
    by apply/mapP; exists (follow_word l w).
Qed.

Definition is_complete (code: seq binary_word): Prop :=
  (code != [::]) /\
  (prefix_code code) /\
  (forall (u: binary_word), exists (v: binary_word),
   (v \in code) && (v >=< u)).

Definition complete (code: seq binary_word): bool :=
  (prefix_code code) && (complete_tree (tree_of_code code)).

Lemma completeP: forall (code: seq binary_word),
  reflect (is_complete code) (complete code).
Proof.
  move => code; apply (iffP andP) => [[Hpref Htree]|].
  - case Hcode: (tree_of_code code == Empty).
    + move: Htree;
      move/tree_of_code_empty: Hcode => /eqP -> //.
    + split => [|];
        first by move: Hcode; by case: code Hpref Htree.
      split => [//|u].
      exists (follow_word (tree_of_code code) u).
      rewrite follow_word_comparable;
        last by rewrite Hcode.
      rewrite andbT -{2}[code]code_of_treeK //.
      by apply follow_word_mem_complete.
  - move => [Hcode [Hpref Htree]]; split => [//|].
    move: Htree.
    rewrite -[code]code_of_treeK //.
    set t := (tree_of_code code).
    have: (t = tree_of_code code) => [//|].
    move: t => t.
    elim: t code Hcode {Hpref} => [[//|w code /=]|l IHl r IHr /=];
      first by move => _ _ H; move: (H [::]) => [].
    case: ifP => [//|Hlr code Hcode Hlr' H].
    rewrite tree_of_code_cat !tree_of_code_prepend.
    (* TODO: here, do casework, then use the binary tree merge
       lemma for case when neither empty.*)
    move: Hlr H.
    case: ifP => [/code_of_tree_nil /eqP ->|Hl];
    case: ifP => [/code_of_tree_nil /eqP -> //|Hr] _ H /=.
    - move: (H [:: false]) => [x /= /andP [/mapP [y _ -> //]]].
    - rewrite /= cats0 in H;
      move: (H [:: true]) => [x /= /andP [/mapP [y _ -> //]]].
    - apply /orP; right; rewrite binary_tree_merget0.
      apply /andP; split.
      + apply IHl with (code_of_tree l).
        * by rewrite Hl.
        * by rewrite tree_of_codeK.
        * move => u; move: (H (false::u)) => [v /andP []].
          rewrite mem_cat => /orP
            [/mapP [w Hw ->]|/mapP [w _ -> //]]. 
          rewrite seqprefix_comparable_cons /= => Hwu.
          by exists w; rewrite Hw Hwu.
      + apply IHr with (code_of_tree r).
        * by rewrite Hr.
        * by rewrite tree_of_codeK.
        * move => u; move: (H (true::u)) => [v /andP []].
          rewrite mem_cat => /orP
            [/mapP [w _ -> //]|/mapP [w Hw ->]]. 
          rewrite seqprefix_comparable_cons /= => Hwu.
          by exists w; rewrite Hw Hwu.
Qed.

