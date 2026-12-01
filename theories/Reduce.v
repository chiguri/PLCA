(** * B の段階 4：耳を外した式 X' が条件と euler を満たす

    X = (P, L, C, A, o) の成分 r に耳 F があり（ear_data）、F の片側 n2 は単独（[n2] ∈ A）、
    もう片側 n1 は Area a1 に属するとき、
    X' = (P' P F, L' L F, (U ++ W) :: C − {n1, n2}, A2, o)、A2 = ((U ++ W) :: (a1 − n1)) :: (A − {a1, [n2]})。 *)

From Stdlib Require Import List Relations Lia Permutation Arith.
From PLCA Require Import EqIn Rotate SetRemove PLCAobject PLCAtrail PLCAconstraints PLCAconsistency.
From PLCA Require Import PLCAvertex PLCAplanar Graph MapEuler Split Ear Components Deepest.
From PLCA Require Import EarDelete EarFace Removable Stage4.
Import ListNotations.

(** ** set_remove を使った「重複なし」の形 *)

Lemma set_remove_in_inv {X : Type} (dec : forall x y : X, {x = y} + {x <> y}) (x y : X) (K : list X) :
  In y (set_remove dec x K) -> In y K.
Proof.
induction K as [| a K IH]; simpl; [tauto |].
destruct (dec x a); [intro H; now right | intros [E | H]; [now left | right; auto]].
Qed.

Lemma NoDup_set_remove_notin {X : Type} (dec : forall x y : X, {x = y} + {x <> y}) (x : X) (K : list X) :
  NoDup K -> ~ In x (set_remove dec x K).
Proof.
induction 1 as [| a K Ha Hnd IH]; simpl; [tauto |].
destruct (dec x a) as [<- | N]; [exact Ha |].
intros [E | H]; [congruence | exact (IH H)].
Qed.

Lemma distinct_of_NoDup {X : Type} (dec : forall x y : X, {x = y} + {x <> y}) (K : list X) :
  NoDup K -> forall x, In x K -> ~ In x (set_remove dec x K).
Proof. intros N x _; apply NoDup_set_remove_notin, N. Qed.

(** eq_area な 2 つの Area の Circuit は回転を除いて対応する *)
Lemma eq_area_circ (a a' : Area) : eq_area a a' -> forall c, In c a -> exists c', In c' a' /\ Rot c c'.
Proof.
induction 1 as [a1 a2 Pm | a c1 c2 R | a1 a2 a3 _ IH1 _ IH2]; intros c Hc.
- exists c; split; [exact (Permutation_in _ Pm Hc) | constructor].
- destruct Hc as [<- | Hc]; [exists c2; split; [now left | exact R] | exists c; split; [now right | constructor]].
- destruct (IH1 c Hc) as [c' [H' R']]; destruct (IH2 c' H') as [c'' [H'' R'']].
  exists c''; split; [exact H'' | exact (Rot_trans _ _ _ R' R'')].
Qed.

(** 長さ 1 以上の 2 つの Circuit が回転で等しければ、Line を共有する *)
Lemma rot_share (c c' : Circuit) : Rot c c' -> c <> [] -> exists d, In d c /\ In d c'.
Proof.
intros R N; destruct c as [| d c0]; [congruence |].
exists d; split; [now left | exact (RotIn d (d :: c0) c' (or_introl eq_refl) R)].
Qed.

Lemma eqin_remove_inv {X : Type} (R : X -> X -> Prop) (dec : forall x y : X, {x = y} + {x <> y}) (y x : X) (K : list X) :
  EqIn R x (remove dec y K) -> EqIn R x K.
Proof.
induction K as [| a K IH]; simpl; [tauto |].
destruct (dec y a); [intro H; right; exact (IH H) | simpl; intros [H | H]; [now left | right; exact (IH H)]].
Qed.

Section Reduce.

Variables (P : list Point) (L : list Line) (C : list Circuit) (A : list Area) (o : Circuit).
Hypothesis CT : PLCAconstraints L C A o.
Hypothesis CS : PLCAconsistency P L C A o.
Hypothesis VX : PLCAvertex P L C.
Hypothesis CN : PLCAconnected P L C A.
Hypothesis EU : PLCAeuler P L C A.

Variables (r y z : Point) (F U W : list Line) (n1 n2 : Circuit) (a1 : Area).
Hypothesis D : ear_data (Pr P L r) (Lr P L r) (Cr P L C r) y z F U W n1 n2.
Hypothesis S2 : In [n2] A.
Hypothesis Ha1 : In a1 A.
Hypothesis I1 : In n1 a1.

Local Notation m := (U ++ W).
Definition a1' : Area := m :: remove eq_listline_dec n1 a1.
Definition P2 : list Point := P' P F.
Definition L2 : list Line := L' L F.
Definition C2 : list Circuit := C' C U W n1 n2.
Definition A2 : list Area := a1' :: remove eq_listcircuit_dec [n2] (remove eq_listcircuit_dec a1 A).

Ltac getCS := destruct CS as (PL & LP & LC & CL & CA & AC & O1 & O2 & CC & AA & DP & DL & DC & DA).

Lemma Hn1 : In n1 C.
Proof. exact (proj1 (proj1 (In_Cr P L C r n1) (ed_n1 _ _ _ _ _ _ _ _ _ _ D))). Qed.
Lemma Hn2 : In n2 C.
Proof. exact (proj1 (proj1 (In_Cr P L C r n2) (ed_n2 _ _ _ _ _ _ _ _ _ _ D))). Qed.
Lemma Ne : n1 <> n2.
Proof. exact (ed_ne12 _ _ _ _ _ _ _ _ _ _ D). Qed.
Lemma R1 : Rot n1 (F ++ U).
Proof. exact (ed_R1 _ _ _ _ _ _ _ _ _ _ D). Qed.
Lemma R2 : Rot n2 (reverse_linelist F ++ W).
Proof. exact (ed_R2 _ _ _ _ _ _ _ _ _ _ D). Qed.
Lemma Wk : walk y F z.
Proof. exact (ed_walk _ _ _ _ _ _ _ _ _ _ D). Qed.
Lemma Fne : F <> [].
Proof. exact (ed_ne _ _ _ _ _ _ _ _ _ _ D). Qed.
Lemma NDF : NoDup (map fst F).
Proof. exact (ed_nd _ _ _ _ _ _ _ _ _ _ D). Qed.
Lemma Nz : ~ In z (tl (map fst F)).
Proof. exact (ed_z _ _ _ _ _ _ _ _ _ _ D). Qed.
Lemma UWne : m <> [].
Proof. exact (ed_UW _ _ _ _ _ _ _ _ _ _ D). Qed.
Lemma FLr (d : Line) : In d F -> LIn d (Lr P L r).
Proof. exact (ed_L _ _ _ _ _ _ _ _ _ _ D d). Qed.
Lemma Out : forall p, In p (tl (map fst F)) -> forall l, In l L -> InPL p l -> LIn l F.
Proof. exact (global_out P L C A o CS r F FLr (ed_out _ _ _ _ _ _ _ _ _ _ D)). Qed.
Lemma UD : forall A0 B d x, F = A0 ++ d :: B -> In x (A0 ++ B) -> ~ eq_ul x d.
Proof. exact (ear_ul_distinct y z F Wk NDF Nz (ed_loop _ _ _ _ _ _ _ _ _ _ D)). Qed.

Lemma PM : PreMap P L C.
Proof. exact (plca_premap P L C A o CT CS VX). Qed.

Lemma F_ends : exists f1 fm F1 F2, F = f1 :: F1 /\ F = F2 ++ [fm] /\ fst f1 = y /\ snd fm = z.
Proof.
destruct (list_case F) as [EF | [f1 [F1 EF1]]]; [exfalso; exact (Fne EF) |].
destruct (@exists_last _ F Fne) as [F2 [fm EF2]].
exists f1, fm, F1, F2; split; [exact EF1 |]; split; [exact EF2 |]; split.
- assert (W' := Wk); rewrite EF1 in W'; exact (proj1 W').
- assert (W' := Wk); rewrite EF2 in W'; destruct (walk_app_inv _ _ _ _ W') as [q [_ [_ X]]]; exact X.
Qed.

Theorem PM2 : PreMap P2 L2 C2.
Proof.
destruct F_ends as [f1 [fm [F1 [F2 [EF1 [EF2 [Ey Ez]]]]]]].
exact (ear_delete_pre P L C F U W n1 n2 y z PM Hn1 Hn2 Ne R1 R2 Wk Fne NDF Out Nz UWne f1 fm F1 F2 EF1 EF2 Ey Ez).
Qed.

(** *** 基本の事実 *)

Lemma in_n1 (d : Line) : In d (F ++ U) -> In d n1.
Proof. intro H; exact (RotIn_r _ _ _ H R1). Qed.
Lemma in_n2 (d : Line) : In d (reverse_linelist F ++ W) -> In d n2.
Proof. intro H; exact (RotIn_r _ _ _ H R2). Qed.

Lemma m_n12 (d : Line) : In d m -> In d n1 \/ In d n2.
Proof. intro H; apply in_app_or in H; destruct H; [left; apply in_n1 | right; apply in_n2]; apply in_or_app; now right. Qed.

Lemma uniqC (c1 c2 : Circuit) (d : Line) : In c1 C -> In c2 C -> In d c1 -> In d c2 -> c1 = c2.
Proof. exact (pm_uniq _ _ _ PM c1 c2 d). Qed.

Lemma m_not_C (c : Circuit) : In c C -> c <> m.
Proof.
intros Hc E.
destruct F_ends as [f1 [fm [F1 [F2 [EF1 _]]]]].
assert (f1F : In f1 F) by (rewrite EF1; now left).
assert (ND1 := Permutation_NoDup (RotPerm _ _ R1) (pm_nodupc _ _ _ PM n1 Hn1)).
assert (ND2 := Permutation_NoDup (RotPerm _ _ R2) (pm_nodupc _ _ _ PM n2 Hn2)).
destruct (list_case m) as [Em | [d [m' Em]]]; [exact (UWne Em) |].
assert (Hd : In d c) by (rewrite E, Em; now left).
destruct (m_n12 d ltac:(rewrite Em; now left)) as [X | X].
- assert (Ec : c = n1) by exact (uniqC _ _ _ Hc Hn1 Hd X). rewrite Ec in E.
  assert (f1m : In f1 m) by (rewrite <- E; apply in_n1, in_or_app; now left).
  apply in_app_or in f1m; destruct f1m as [Y | Y].
  + exact (nodup_app_disj _ _ ND1 f1 f1F Y).
  + apply Ne, (uniqC _ _ f1 Hn1 Hn2); [apply in_n1, in_or_app; now left | apply in_n2, in_or_app; now right].
- assert (Ec : c = n2) by exact (uniqC _ _ _ Hc Hn2 Hd X). rewrite Ec in E.
  assert (rF1 : In (reverse f1) (reverse_linelist F)) by (apply in_rll; rewrite reverse_reverse'; exact f1F).
  assert (rm : In (reverse f1) m) by (rewrite <- E; apply in_n2, in_or_app; now left).
  apply in_app_or in rm; destruct rm as [Y | Y].
  + apply Ne, (uniqC _ _ (reverse f1) Hn1 Hn2); [apply in_n1, in_or_app; now right | apply in_n2, in_or_app; now left].
  + exact (nodup_app_disj _ _ ND2 _ rF1 Y).
Qed.

Lemma In_C2 (c : Circuit) : In c C2 <-> c = m \/ (In c C /\ c <> n1 /\ c <> n2).
Proof.
unfold C2, C'; simpl; split.
- intros [E | H]; [left; congruence | right; apply in_remove in H; destruct H as [H N2]; apply in_remove in H; tauto].
- intros [E | [H [N1 N2]]]; [left; congruence | right; apply in_in_remove; auto; apply in_in_remove; auto].
Qed.

Lemma a1_ne_n2 : a1 <> [n2].
Proof. intro E; rewrite E in I1; destruct I1 as [X | []]; exact (Ne (eq_sym X)). Qed.

Lemma In_A2 (a : Area) : In a A2 <-> a = a1' \/ (In a A /\ a <> a1 /\ a <> [n2]).
Proof.
unfold A2; simpl; split.
- intros [E | H]; [left; congruence | right; apply in_remove in H; destruct H as [H N2]; apply in_remove in H; tauto].
- intros [E | [H [N1 N2]]]; [left; congruence | right; apply in_in_remove; auto; apply in_in_remove; auto].
Qed.

Lemma area_n1 (a : Area) : In a A -> In n1 a -> a = a1.
Proof. getCS; intros Ha Hn; exact (AA n1 a a1 Ha Ha1 Hn I1). Qed.
Lemma area_n2 (a : Area) : In a A -> In n2 a -> a = [n2].
Proof. getCS; intros Ha Hn; exact (AA n2 a [n2] Ha S2 Hn (or_introl eq_refl)). Qed.

Lemma o_not_n1 : o <> n1.
Proof. intro E; apply (o_not_in_area P L C A o CS a1 Ha1); rewrite E; exact I1. Qed.
Lemma o_not_n2 : o <> n2.
Proof. intro E; apply (o_not_in_area P L C A o CS [n2] S2); rewrite E; now left. Qed.

Lemma a1'_C2 (c : Circuit) : In c a1' -> In c C2.
Proof.
getCS; intros [<- | H]; apply In_C2; [now left | right].
apply in_remove in H; destruct H as [H N]; split; [exact (AC c a1 Ha1 H) |]; split; [exact N |].
intro E; subst c; apply a1_ne_n2; apply (area_n2 a1 Ha1 H).
Qed.

(** *** consistency *)

Theorem CS2 : PLCAconsistency P2 L2 C2 A2 o.
Proof.
assert (CS' := CS); destruct CS' as (PL & LP & LC & CL & CA & AC & O1 & O2 & CC & AA & DP & DL & DC & DA).
assert (M2 := PM2).
assert (NDA : NoDup A) by exact (NoDup_A P L C A o CS).
assert (AC2 : forall c a, In a A2 -> In c a -> In c C2).
{ intros c a Ha Hc; apply In_A2 in Ha; destruct Ha as [-> | [Ha [N1 N2]]]; [exact (a1'_C2 c Hc) |].
  apply In_C2; right; split; [exact (AC c a Ha Hc) |]; split; intro E; subst c;
    [apply N1, (area_n1 a Ha Hc) | apply N2, (area_n2 a Ha Hc)]. }
assert (AA2 : forall c a a', In a A2 -> In a' A2 -> In c a -> In c a' -> a = a').
{ assert (Half : forall c a', In a' A /\ a' <> a1 /\ a' <> [n2] -> In c a1' -> In c a' -> False).
  { intros c a' [Ha' [N1 N2]] Hc Hc'. destruct Hc as [<- | Hc].
    - exact (m_not_C m (AC m a' Ha' Hc') eq_refl).
    - apply in_remove in Hc; exact (N1 (AA c a' a1 Ha' Ha1 Hc' (proj1 Hc))). }
  intros c a a' Ha Ha' Hc Hc'; apply In_A2 in Ha, Ha'.
  destruct Ha as [-> | Ha], Ha' as [-> | Ha']; [reflexivity | exfalso; exact (Half c a' Ha' Hc Hc') | exfalso; exact (Half c a Ha Hc' Hc) |].
  exact (AA c a a' (proj1 Ha) (proj1 Ha') Hc Hc'). }
assert (NDA2 : NoDup A2).
{ unfold A2; constructor; [| apply NoDup_remove_gen, NoDup_remove_gen, NDA].
  intro H; apply in_remove in H; destruct H as [H N2]; apply in_remove in H; destruct H as [H N1].
  exact (m_not_C m (AC m a1' H ltac:(now left)) eq_refl). }
repeat split.
- exact (pm_PL _ _ _ M2).
- exact (pm_LP _ _ _ M2).
- intros l Hl; destruct (pm_dart _ _ _ M2 l Hl) as [c [Hc I]]; exists c; tauto.
- intros l c Hc Hl; exact (pm_CL _ _ _ M2 c l Hc Hl).
- intros c Hc No; apply In_C2 in Hc; destruct Hc as [-> | [Hc [N1 N2]]]; [exists a1'; split; [now left | apply In_A2; now left] |].
  destruct (CA c Hc No) as [a [Ica Ha]].
  destruct (eq_listcircuit_dec a a1) as [-> | Na1].
  + exists a1'; split; [right; apply in_in_remove; assumption | apply In_A2; now left].
  + exists a; split; [exact Ica |]; apply In_A2; right; split; [exact Ha |]; split; [exact Na1 |].
    intro E; subst a; destruct Ica as [E | []]; congruence.
- intros c a Ha Hc; exact (AC2 c a Ha Hc).
- apply In_C2; right; split; [exact O1 |]; split; [exact o_not_n1 | exact o_not_n2].
- intros a Ha Ho; apply In_A2 in Ha; destruct Ha as [-> | [Ha _]]; [| exact (O2 a Ha Ho)].
  destruct Ho as [R | Ho].
  + assert (No : o <> []) by (intro E; assert (Le := pm_len _ _ _ PM o O1); rewrite E in Le; simpl in Le; lia).
    destruct (rot_share o m R No) as [d [Io Im]].
    destruct (m_n12 d Im) as [X | X]; [apply o_not_n1, (uniqC _ _ d O1 Hn1 Io X) | apply o_not_n2, (uniqC _ _ d O1 Hn2 Io X)].
  + apply (O2 a1 Ha1), (eqin_remove_inv _ eq_listline_dec n1 o a1 Ho).
- intros l c1 c2 H1 H2 I1' I2'; exact (pm_uniq _ _ _ M2 c1 c2 l H1 H2 I1' I2').
- exact AA2.
- intros p _; apply (NoDup_set_remove_notin eq_point_dec p P2), (pm_NoDupP _ _ _ M2).
- intros l Hl HL; apply LIn_cases in HL.
  assert (N := pm_NoDupL _ _ _ M2).
  destruct HL as [X | X]; apply (NoDup_set_remove_notin eq_dline_dec l L2 N).
  + exact X.
  + assert (E := pm_ulL _ _ _ M2 _ _ (set_remove_in_inv _ _ _ _ X) Hl ltac:(constructor 2; apply reverse_reverse')).
    rewrite E in X; exact X.
- intros c Hc HR; apply (NoDup_set_remove_notin eq_listline_dec c C2 (pm_NoDupC _ _ _ M2)).
  apply EqIn_In in HR; destruct HR as [c' [R Ic']].
  assert (Hc' := set_remove_in_inv _ _ _ _ Ic').
  assert (Ne0 : c <> []) by (intro E; assert (Le := pm_len _ _ _ M2 c Hc); rewrite E in Le; simpl in Le; lia).
  destruct (rot_share c c' R Ne0) as [d [I I']].
  rewrite <- (pm_uniq _ _ _ M2 c c' d Hc Hc' I I') in Ic'; exact Ic'.
- intros a Ha HA; apply (NoDup_set_remove_notin eq_listcircuit_dec a A2 NDA2).
  apply EqIn_In in HA; destruct HA as [a' [E Ia']].
  assert (Ha' := set_remove_in_inv _ _ _ _ Ia').
  assert (Hne : exists c, In c a).
  { apply In_A2 in Ha; destruct Ha as [-> | [Ha _]]; [exists m; now left |].
    destruct CT as (_ & _ & AT & _); destruct (AT a Ha) as [_ [_ La]]; destruct a as [| c a0]; [simpl in La; lia | exists c; now left]. }
  destruct Hne as [c Hc]. destruct (eq_area_circ a a' E c Hc) as [c' [Hc' R]].
  assert (Ne0 : c <> []) by (intro E0; assert (Le := pm_len _ _ _ M2 c (AC2 c a Ha Hc)); rewrite E0 in Le; simpl in Le; lia).
  destruct (rot_share c c' R Ne0) as [d [I I']].
  rewrite <- (pm_uniq _ _ _ M2 c c' d (AC2 c a Ha Hc) (AC2 c' a' Ha' Hc') I I') in Hc'.
  rewrite <- (AA2 c a a' Ha Ha' Hc Hc') in Ia'; exact Ia'.
Qed.

End Reduce.
