(** * B の段階 4：足し戻しのための補題

    - リストの補題（listR の右からの取り出し、set_remove と並べ替え、walk から simplepath）。
    - 回転の分け方：U ++ W の回転は、W が途切れずに並ぶか、U が途切れずに並ぶかのどちらか。
    - ≈' で、つないだ Circuit m とその Area a1' に対応するものを Y' から取り出す。 *)

From Stdlib Require Import List Relations Lia Permutation Arith.
From PLCA Require Import EqIn Rotate SetRemove PLCAobject PLCAtrail PLCApath PLCAconstraints PLCAconsistency.
From PLCA Require Import PLCAvertex PLCAplanar Graph MapEuler Components Reduce PLCAeq2.
Import ListNotations.

(** ** リストの補題 *)

Lemma listR_in_r {X Y : Type} (R : X -> Y -> Prop) (K : list X) (K' : list Y) (y : Y) :
  listR R K K' -> In y K' -> exists x K1 K1', In x K /\ R x y /\ Permutation K (x :: K1) /\ Permutation K' (y :: K1') /\ listR R K1 K1'.
Proof.
intros [M [Pm F]] Hy.
assert (HyM : In y M) by exact (Permutation_in _ Pm Hy).
destruct (in_split _ _ HyM) as [M1 [M2 EM]]; subst M.
apply Forall2_app_inv_r in F; destruct F as [K1 [K2 [F1 [F2 EK]]]].
inversion F2 as [| x ? K2' ? Hxy F2']; subst.
exists x, (K1 ++ K2'), (M1 ++ M2); repeat split.
- apply in_or_app; right; now left.
- exact Hxy.
- apply Permutation_sym, Permutation_middle.
- eapply Permutation_trans; [exact Pm | apply Permutation_sym, Permutation_middle].
- exists (M1 ++ M2); split; [reflexivity | apply Forall2_app; assumption].
Qed.

Lemma perm_set_remove {X : Type} (dec : forall x y : X, {x = y} + {x <> y}) (x : X) (K : list X) :
  In x K -> Permutation K (x :: set_remove dec x K).
Proof.
induction K as [| a K IH]; intro H; [destruct H |]; simpl.
destruct (dec x a) as [<- | N]; [reflexivity |].
destruct H as [E | H]; [congruence |].
eapply Permutation_trans; [apply perm_skip, IH, H | apply perm_swap].
Qed.

Lemma perm_set_remove_cons {X : Type} (dec : forall x y : X, {x = y} + {x <> y}) (x : X) (K K1 : list X) :
  Permutation K (x :: K1) -> Permutation (set_remove dec x K) K1.
Proof.
intro Pm. assert (H : In x K) by (apply (Permutation_in _ (Permutation_sym Pm)); now left).
apply (Permutation_cons_inv (a := x)). eapply Permutation_trans; [apply Permutation_sym, perm_set_remove, H | exact Pm].
Qed.

Lemma perm_remove_cons {X : Type} (dec : forall x y : X, {x = y} + {x <> y}) (x : X) (K : list X) :
  NoDup K -> In x K -> Permutation K (x :: remove dec x K).
Proof.
induction 1 as [| a K Ha Hnd IH]; intro H; [destruct H |]; simpl.
destruct (dec x a) as [<- | N]; [rewrite notin_remove; [reflexivity | exact Ha] |].
destruct H as [E | H]; [congruence |].
eapply Permutation_trans; [apply perm_skip, IH, H | apply perm_swap].
Qed.

Lemma walk_simplepath (a b : Point) (ll : list Line) :
  walk a ll b -> NoDup (map fst ll ++ [b]) -> simplepath a b (map fst ll ++ [b]) ll.
Proof.
revert a; induction ll as [| d ll IH]; intros a W N; simpl in W.
- subst; constructor.
- destruct W as [Ed W]; simpl in N |- *; apply NoDup_cons_iff in N; destruct N as [Na N].
  destruct d as [p q]; simpl in *; subst p.
  constructor; [apply IH; assumption | exact Na].
Qed.

(** ** ≈' から、つないだ Circuit とその Area に対応するものを取り出す *)


Section Extract.

Variables (P : list Point) (L : list Line) (C : list Circuit) (A : list Area) (o : Circuit).
Hypothesis CT : PLCAconstraints L C A o.
Hypothesis CS : PLCAconsistency P L C A o.
Hypothesis VX : PLCAvertex P L C.
Hypothesis CN : PLCAconnected P L C A.
Hypothesis EU : PLCAeuler P L C A.
Variables (r y z : Point) (F U W : list Line) (n1 n2 : Circuit) (a1 : Area).
Hypothesis D : Removable.ear_data (Pr P L r) (Lr P L r) (Cr P L C r) y z F U W n1 n2.
Hypothesis S2 : In [n2] A.
Hypothesis Ha1 : In a1 A.
Hypothesis I1 : In n1 a1.

Variables (P' : list Point) (L' : list Line) (C' : list Circuit) (A' : list Area) (o' : Circuit).
Hypothesis HE : PLCAeq2 P' L' C' A' o' (P2 P F) (L2 L F) (C2 C U W n1 n2) (A2 A U W n1 n2 a1) o.
Hypothesis CSY : PLCAconsistency P' L' C' A' o'.

Local Notation m := (U ++ W).

Theorem extract : exists a' m',
  In a' A' /\ In m' a' /\ Rot m' m /\
  listR Rot (set_remove eq_listline_dec m' a') (remove eq_listline_dec n1 a1) /\
  listR (listR Rot) (set_remove eq_listcircuit_dec a' A') (remove eq_listcircuit_dec [n2] (remove eq_listcircuit_dec a1 A)) /\
  listR Rot (set_remove eq_listline_dec m' C') (remove (list_eq_dec eq_dline_dec) n2 (remove (list_eq_dec eq_dline_dec) n1 C)).
Proof.
destruct HE as (Pm & LR & CR & AR & Ro).
assert (M2 := PM2 P L C A o CT CS VX r y z F U W n1 n2 D).
destruct (listR_in_r _ A' (A2 A U W n1 n2 a1) (a1' U W n1 a1) AR ltac:(left; reflexivity)) as [a' [A1 [A1' [Ha' [Ra' [PA [PA2 RA]]]]]]].
destruct (listR_in_r _ a' (a1' U W n1 a1) m Ra' ltac:(left; reflexivity)) as [m' [a1x [a1x' [Hm' [Rm [Pa [Pa1 Ra]]]]]]].
assert (Hm'C : In m' C') by (destruct CSY as (_ & _ & _ & _ & _ & AC & _); exact (AC m' a' Ha' Hm')).
destruct (listR_in _ C' (C2 C U W n1 n2) m' CR Hm'C) as [yc [C1 [C1' [Hyc [Rc [PC [PC2 RC]]]]]]].
assert (Eyc : yc = m).
{ assert (R' : Rot yc m) by exact (Rot_trans _ _ _ (Rot_sym _ _ Rc) Rm).
  assert (Ne0 : yc <> []) by (intro E; assert (Le := pm_len _ _ _ M2 yc Hyc); rewrite E in Le; simpl in Le; lia).
  destruct (rot_share yc m R' Ne0) as [d [I I']].
  exact (pm_uniq _ _ _ M2 yc m d Hyc ltac:(left; reflexivity) I I'). }
subst yc.
exists a', m'; split; [exact Ha' |]; split; [exact Hm' |]; split; [exact Rm |]; split; [| split].
- apply (listR_perm_l _ a1x); [| apply Permutation_sym, perm_set_remove_cons, Pa].
  apply (listR_perm_r _ _ a1x' _ Ra). apply Permutation_sym, (Permutation_cons_inv (a := m)); exact Pa1.
- apply (listR_perm_l _ A1); [| apply Permutation_sym, perm_set_remove_cons, PA].
  apply (listR_perm_r _ _ A1' _ RA). apply Permutation_sym, (Permutation_cons_inv (a := a1' U W n1 a1)); exact PA2.
- apply (listR_perm_l _ C1); [| apply Permutation_sym, perm_set_remove_cons, PC].
  apply (listR_perm_r _ _ C1' _ RC). apply Permutation_sym, (Permutation_cons_inv (a := m)); exact PC2.
Qed.

End Extract.
