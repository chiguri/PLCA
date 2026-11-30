(** * 最も深い成分（B の段階 3 の前半）

    Circuit c が「単独」とは、[c] だけからなる Area があること（穴のない面）。
    outermost は単独でない。成分 r の単独でない Circuit の数を N_r とする。
    - どの成分でも N_r ≥ 1（すべて単独なら、connected からその成分の外へ出られず、outermost もその成分に入って矛盾）。
    - euler のもとで、ある成分で N_r = 1（数え上げ：Σ N_r ≤ 2k − 1）。
    この成分 K が「最も深い成分」で、K の Circuit は 1 つ（c0）を除いてすべて単独。 *)

From Stdlib Require Import List Arith Lia Permutation.
From PLCA Require Import EqIn Rotate SetRemove PLCAobject PLCAconstraints PLCAconsistency.
From PLCA Require Import PLCAvertex PLCAplanar Graph MapEuler Components.
Import ListNotations.

Lemma length_filter_Perm {X : Type} (f : X -> bool) (l l' : list X) :
  Permutation l l' -> length (filter f l) = length (filter f l').
Proof.
intro H; apply Permutation_length.
induction H as [| x l l' _ IH | x y l | l l' l'' _ IH1 _ IH2]; simpl.
- constructor.
- destruct (f x); [constructor |]; exact IH.
- destruct (f x), (f y); try constructor; reflexivity.
- eapply Permutation_trans; eassumption.
Qed.

Lemma length_filter_concat {X : Type} (f : X -> bool) (K : list (list X)) :
  length (filter f (concat K)) = list_sum (map (fun a => length (filter f a)) K).
Proof. induction K as [| a K IH]; simpl; [reflexivity | rewrite filter_app, length_app, IH; reflexivity]. Qed.

Lemma length_concat_sum {X : Type} (K : list (list X)) :
  length (concat K) = list_sum (map (@length X) K).
Proof. induction K as [| a K IH]; simpl; [reflexivity | rewrite length_app, IH; reflexivity]. Qed.

Lemma list_sum_le_map {X : Type} (f g : X -> nat) (K : list X) :
  (forall x, In x K -> f x <= g x) -> list_sum (map f K) <= list_sum (map g K).
Proof.
induction K as [| a K IH]; intro H; simpl; [lia |].
assert (f a <= g a) by (apply H; now left). assert (list_sum (map f K) <= list_sum (map g K)) by (apply IH; intros; apply H; now right). lia.
Qed.

Lemma NoDup_concat_gen {X : Type} (K : list (list X)) :
  NoDup K -> (forall a, In a K -> NoDup a) ->
  (forall a1 a2 x, In a1 K -> In a2 K -> In x a1 -> In x a2 -> a1 = a2) -> NoDup (concat K).
Proof.
induction 1 as [| a K Ha Hnd IH]; intros H1 H2; simpl; [constructor |].
apply NoDup_app_gen; [apply H1; now left | apply IH; [intros; apply H1; now right | intros; eapply H2; eauto; now right] |].
intros x I1 I2; apply in_concat in I2; destruct I2 as [a' [Ha' I2]].
assert (E : a = a') by (apply (H2 a a' x); auto; [now left | now right]).
subst; contradiction.
Qed.

Lemma filter_comm {X : Type} (f g : X -> bool) (l : list X) :
  filter f (filter g l) = filter g (filter f l).
Proof.
induction l as [| x l IH]; simpl; [reflexivity |].
destruct (g x) eqn:G, (f x) eqn:F; simpl; rewrite ?G, ?F, IH; reflexivity.
Qed.

Lemma filter_remove_S {X : Type} (dec : forall x y : X, {x = y} + {x <> y}) (f : X -> bool) (x : X) (l : list X) :
  NoDup l -> In x l -> f x = true -> length (filter f l) = S (length (filter f (remove dec x l))).
Proof.
induction 1 as [| c l Hc Hnd IH]; intros Hx Fx; [destruct Hx |].
simpl; destruct (dec x c) as [<- | Nc].
- rewrite Fx, notin_remove; [reflexivity | exact Hc].
- destruct Hx as [E | Hx]; [congruence |].
  simpl; destruct (f c); simpl; rewrite (IH Hx Fx); reflexivity.
Qed.

Lemma sum_pred2 {X : Type} (K : list (list X)) :
  (forall a, In a K -> 1 <= length a) ->
  list_sum (map (fun a => 2 * (length a - 1)) K) + 2 * length K = 2 * list_sum (map (@length X) K).
Proof.
induction K as [| a K IH]; intro H; [reflexivity |].
assert (Cons : forall (f : list X -> nat) x l, list_sum (map f (x :: l)) = f x + list_sum (map f l)) by reflexivity.
rewrite !Cons; change (length (a :: K)) with (S (length K)).
assert (1 <= length a) by (apply H; now left).
assert (E := IH (fun b Hb => H b (or_intror Hb))). lia.
Qed.

Section Deepest.

Variables (P : list Point) (L : list Line) (C : list Circuit) (A : list Area) (o : Circuit).

Hypothesis CT : PLCAconstraints L C A o.
Hypothesis CS : PLCAconsistency P L C A o.
Hypothesis VX : PLCAvertex P L C.
Hypothesis CN : PLCAconnected P L C A.

Ltac getCS := destruct CS as (PL & LP & LC & CL & CA & AC & O1 & O2 & CC & AA & DP & DL & DC & DA).

Notation rep := (rep P L).
Notation cpt := cpt.
Notation Cr := (Cr P L C).
Notation R := (R P L).

(** 単独の Circuit *)
Definition sole_b (c : Circuit) : bool := if in_dec eq_listcircuit_dec [c] A then true else false.
Definition sole (c : Circuit) : Prop := In [c] A.

Lemma sole_b_iff (c : Circuit) : sole_b c = true <-> sole c.
Proof. unfold sole_b, sole; destruct (in_dec eq_listcircuit_dec [c] A); split; congruence || tauto. Qed.

Definition N (r : Point) : nat := length (filter (fun c => negb (sole_b c)) (Cr r)).

Lemma o_not_sole : ~ sole o.
Proof. intro H; exact (o_not_in_area P L C A o CS [o] H (or_introl eq_refl)). Qed.

(** 成分に属するかどうかは PLCAconnect で保たれる（その成分の Circuit がすべて単独のとき） *)
Definition W (r : Point) (x : object) : Prop :=
  match x with
  | o_point p => rep p = r
  | o_line l => rep (fst l) = r
  | o_circuit c => rep (cpt c) = r
  | o_area a => exists c, In c a /\ rep (cpt c) = r
  end.

Lemma world (r : Point) :
  (forall c, In c (Cr r) -> c <> o -> sole c) ->
  forall x y, PLCAconnect P L C A x y -> (W r x <-> W r y).
Proof.
intros Hs; assert (CS' := CS); destruct CS' as (PL & LP & LC & CL & CA & AC & O1 & O2 & CC & AA & DP & DL & DC & DA).
induction 1 as [p l Hp Hl Hpl | l c Hl Hc Hlc | c a Hc Ha Hca | x y _ IH | x y z _ IH1 _ IH2]; simpl.
- destruct Hpl as [<- | <-]; [tauto |].
  rewrite (line_rep P L C A o CS l (In_LIn _ _ Hl)); tauto.
- apply LIn_cases in Hlc; destruct Hlc as [I | I].
  + rewrite (proj1 (circ_rep P L C A o CT CS c l Hc I)); tauto.
  + rewrite <- (line_rep P L C A o CS l (In_LIn _ _ Hl)).
    assert (E := proj1 (circ_rep P L C A o CT CS c (reverse l) Hc I)); destruct l; simpl in *; rewrite E; tauto.
- split; [intro H; exists c; tauto |].
  intros [c' [I E]].
  assert (Hc' : In c' C) by exact (AC c' a Ha I).
  assert (No : c' <> o) by (intros ->; exact (o_not_in_area P L C A o CS a Ha I)).
  assert (S := Hs c' ltac:(apply In_Cr; tauto) No).
  assert (E1 := area_of_spec P L C A o CS a c' Ha I).
  assert (E2 := area_of_spec P L C A o CS [c'] c' S (or_introl eq_refl)).
  rewrite E1 in E2; rewrite E2 in Hca; destruct Hca as [<- | []]; exact E.
- tauto.
- tauto.
Qed.

(** その成分の（outermost 以外の）Circuit がすべて単独なら、すべての Point がその成分にある *)
Lemma world_all (r : Point) :
  In r R -> (forall c, In c (Cr r) -> c <> o -> sole c) -> forall p, In p P -> rep p = r.
Proof.
intros Hr Hs q Hq.
destruct (In_R_inv P L r Hr) as [p [Hp ->]].
apply (world (rep p) Hs (o_point p) (o_point q)); [apply CN; assumption | reflexivity].
Qed.

Theorem N_pos (r : Point) : In r R -> 1 <= N r.
Proof.
intro Hr; destruct (Nat.eq_dec (N r) 0) as [Z | NZ]; [exfalso | lia].
assert (Hs : forall c, In c (Cr r) -> sole c).
{ intros c Hc; apply sole_b_iff; destruct (sole_b c) eqn:E; [reflexivity | exfalso].
  unfold N in Z; apply length_zero_iff_nil in Z.
  assert (I : In c (filter (fun c => negb (sole_b c)) (Cr r))) by (apply filter_In; rewrite E; tauto).
  rewrite Z in I; exact I. }
assert (CS' := CS); destruct CS' as (PL & LP & LC & CL & CA & AC & O1 & O2 & CC & AA & DP & DL & DC & DA).
assert (Ho : rep (cpt o) = r)
  by (apply (world_all r Hr (fun c H _ => Hs c H)), (cpt_in P L C A o CT CS o O1)).
apply o_not_sole, Hs, In_Cr; tauto.
Qed.

(** Area の Circuit を並べると、outermost 以外の Circuit の並べ替え *)
Lemma areas_perm : Permutation (concat A) (remove eq_listline_dec o C).
Proof.
assert (CS' := CS); destruct CS' as (PL & LP & LC & CL & CA & AC & O1 & O2 & CC & AA & DP & DL & DC & DA).
destruct CT as (LT & CTc & AT & OT).
apply NoDup_Permutation.
- apply NoDup_concat_gen; [exact (NoDup_A P L C A o CS) | |].
  + intros a Ha; destruct (AT a Ha) as [_ [D _]].
    apply (distinct_NoDup eq_listline_dec); intros x Hx Hx'; apply (D x Hx), (In_EqIn Rot rotSame x _ Hx').
  + intros a1 a2 x H1 H2 I1 I2; exact (AA x a1 a2 H1 H2 I1 I2).
- apply NoDup_remove_gen, (NoDup_C P L C A o CS).
- intro c; rewrite in_concat; split.
  + intros [a [Ha Hc]]; apply in_in_remove; [intros ->; exact (o_not_in_area P L C A o CS a Ha Hc) | exact (AC c a Ha Hc)].
  + intro H; apply in_remove in H; destruct H as [Hc No]; destruct (CA c Hc No) as [a [I Ha]]; exists a; tauto.
Qed.

Hypothesis EU : PLCAeuler P L C A.

Theorem deepest : exists r, In r R /\ N r = 1.
Proof.
assert (CS' := CS); destruct CS' as (PL & LP & LC & CL & CA & AC & O1 & O2 & CC & AA & DP & DL & DC & DA).
assert (CT' := CT); destruct CT' as (LT & CTc & AT & OT).
destruct (euler_tight P L C A o CT CS VX CN EU) as [Ek _].
set (ns := fun c => negb (sole_b c)).
(* 単独でない Circuit の総数 *)
assert (Sum : lsum R N = length (filter ns C)).
{ unfold N; rewrite (lsum_ext R _ (fun r => length (filter (fun c => Nat.eqb (rep (cpt c)) r) (filter ns C)))).
  - apply (lsum_filter (fun c => rep (cpt c))); [apply NoDup_R |].
    intros c Hc; apply filter_In in Hc; apply In_R, (cpt_in P L C A o CT CS), Hc.
  - intro r; unfold Components.Cr; rewrite filter_comm; reflexivity. }
(* outermost 以外では、Area ごとに数える *)
assert (Ho : length (filter ns C) = S (length (filter ns (remove eq_listline_dec o C)))).
{ apply filter_remove_S; [exact (NoDup_C P L C A o CS) | exact O1 |].
  unfold ns; destruct (sole_b o) eqn:E; [apply sole_b_iff in E; exfalso; exact (o_not_sole E) | reflexivity]. }
assert (Bound : length (filter ns (remove eq_listline_dec o C)) <= 2 * (length C - 1 - length A)).
{ rewrite <- (length_filter_Perm ns _ _ areas_perm), length_filter_concat.
  assert (LC1 : length (concat A) = length C - 1).
  { rewrite (Permutation_length areas_perm). assert (E := remove_length_in eq_listline_dec o C (NoDup_C P L C A o CS) O1); lia. }
  rewrite length_concat_sum in LC1.
  assert (Each : forall a, In a A -> length (filter ns a) <= 2 * (length a - 1)).
  { intros a Ha; destruct (AT a Ha) as [_ [_ La]].
    destruct a as [| c [| c' a']]; simpl in La |- *; [lia | |].
    - unfold ns; rewrite (proj2 (sole_b_iff c) Ha); simpl; lia.
    - assert (Lf := filter_length_le ns (c :: c' :: a')); simpl in Lf |- *; lia. }
  assert (Ge1 : forall a, In a A -> 1 <= length a) by (intros a Ha; destruct (AT a Ha) as [_ [_ La]]; exact La).
  apply (list_sum_le_map _ (fun a => 2 * (length a - 1))) in Each.
  assert (Lin : list_sum (map (fun a => 2 * (length a - 1)) A) + 2 * length A = 2 * list_sum (map (@length Circuit) A)).
  { apply sum_pred2, Ge1. }
  unfold Area in *; lia. }
assert (Hk : 1 <= length R).
{ destruct R as [| r0 R'] eqn:ER; simpl; [exfalso | lia].
  assert (I := In_R P L (cpt o) (cpt_in P L C A o CT CS o O1)); fold R in I; rewrite ER in I; exact I. }
(* N_r ≥ 2 がすべての成分で成り立つとすると、和が大きすぎる *)
destruct (Exists_dec (fun r => N r <= 1) R (fun r => le_dec (N r) 1)) as [Ex | NEx].
- apply Exists_exists in Ex; destruct Ex as [r [Hr Le]]; exists r; split; [exact Hr |].
  assert (1 <= N r) by exact (N_pos r Hr). lia.
- exfalso.
  assert (All : forall r, In r R -> 2 <= N r).
  { intros r Hr; destruct (le_dec (N r) 1) as [Le | Gt]; [| lia].
    exfalso; apply NEx, Exists_exists; exists r; tauto. }
  assert (Le := lsum_le R (fun _ => 2) N All); rewrite lsum_const in Le.
  unfold Point in *; lia.
Qed.

End Deepest.
