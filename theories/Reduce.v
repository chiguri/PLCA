(** * B の段階 4：耳を外した式 X' が条件と euler を満たす

    X = (P, L, C, A, o) の成分 r に耳 F があり（ear_data）、F の片側 n2 は単独（[n2] ∈ A）、
    もう片側 n1 は Area a1 に属するとき、
    X' = (P' P F, L' L F, (U ++ W) :: C − {n1, n2}, A2, o)、A2 = ((U ++ W) :: (a1 − n1)) :: (A − {a1, [n2]})。 *)

From Stdlib Require Import List Relations Lia Permutation Arith.
From PLCA Require Import EqIn Rotate SetRemove PLCAobject PLCAtrail PLCAconstraints PLCAconsistency.
From PLCA Require Import PLCAvertex PLCAplanar Graph MapEuler Split Ear Components Deepest.
From PLCA Require Import EarDelete EarFace Removable Stage3 Stage4.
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

(** *** constraints *)

Lemma m_rep (d : Line) : In d m -> rep P L (fst d) = r /\ rep P L (snd d) = r.
Proof.
intro H.
assert (Rn : forall n, In n (Cr P L C r) -> In d n -> rep P L (fst d) = r /\ rep P L (snd d) = r).
{ intros n Hn Hd; apply In_Cr in Hn; destruct Hn as [Hn En].
  destruct (circ_rep P L C A o CT CS n d Hn Hd) as [E1 E2]; rewrite E1, E2, En; split; reflexivity. }
destruct (m_n12 d H) as [X | X]; [exact (Rn n1 (ed_n1 _ _ _ _ _ _ _ _ _ _ D) X) | exact (Rn n2 (ed_n2 _ _ _ _ _ _ _ _ _ _ D) X)].
Qed.

Lemma rep_n1 : rep P L (cpt n1) = r.
Proof. exact (proj2 (proj1 (In_Cr P L C r n1) (ed_n1 _ _ _ _ _ _ _ _ _ _ D))). Qed.

Lemma m_not_pc (c : Circuit) : In c a1 -> c <> n1 -> ~ point_connect m c.
Proof.
intros Hc Nc [l1 [l2 [p [I1' [I2' [P1 P2']]]]]].
assert (Hc' : In c C) by (destruct CS as (_ & _ & _ & _ & _ & AC & _); exact (AC c a1 Ha1 Hc)).
assert (Rp1 : rep P L p = r) by (destruct (m_rep l1 I1') as [E1 E2]; destruct P1 as [<- | <-]; assumption).
assert (Rp2 : rep P L p = rep P L (cpt c)) by (destruct (circ_rep P L C A o CT CS c l2 Hc' I2') as [E1 E2]; destruct P2' as [<- | <-]; assumption).
apply (same_area_comp P L C A o CT CS VX CN EU a1 c n1 Ha1 Hc I1 Nc).
rewrite <- Rp2, Rp1, rep_n1; reflexivity.
Qed.

Lemma pc_sym (c1 c2 : Circuit) : point_connect c1 c2 -> point_connect c2 c1.
Proof. intros [l1 [l2 [p H]]]; exists l2, l1, p; tauto. Qed.

Lemma a1_nodup : NoDup a1.
Proof.
destruct CT as (_ & _ & AT & _); destruct (AT a1 Ha1) as [_ [D' _]].
apply (distinct_NoDup eq_listline_dec); intros x Hx Hx'; apply (D' x Hx), (In_EqIn Rot rotSame x _ Hx').
Qed.

Theorem CT2 : PLCAconstraints L2 C2 A2 o.
Proof.
assert (CT' := CT); destruct CT' as (LT & CTc & AT & OT).
assert (M2 := PM2).
split; [| split; [| split]].
- intros l Hl; exact (pm_noloop _ _ _ M2 l Hl).
- intros c Hc; apply In_C2 in Hc; destruct Hc as [-> | [Hc _]]; [| exact (CTc c Hc)].
  destruct (m_trail _ _ _ (Cr_two_sided P L C A o CT r) y z F U W n1 n2 D) as [[x [pl T]] Le].
  split; [exists x, pl; exact T | exact Le].
- intros a Ha; apply In_A2 in Ha; destruct Ha as [-> | [Ha _]]; [| exact (AT a Ha)].
  destruct (AT a1 Ha1) as [AT1 [AT2 AT3]].
  split; [| split; [| simpl; lia]].
  + intros c1 c2 H1 H2 N12.
    assert (Side : forall c, In c (remove eq_listline_dec n1 a1) -> ~ point_connect m c /\ ~ line_connect m c).
    { intros c Hc; apply in_remove in Hc; destruct Hc as [Hc Nc].
      split; [exact (m_not_pc c Hc Nc) | intro X; exact (m_not_pc c Hc Nc (lc_only_if_pc _ _ X))]. }
    destruct H1 as [<- | H1], H2 as [<- | H2].
    * congruence.
    * exact (Side c2 H2).
    * destruct (Side c1 H1) as [Sa Sb]; split; [intro X; exact (Sa (pc_sym _ _ X)) | intro X; exact (Sa (pc_sym _ _ (lc_only_if_pc _ _ X)))].
    * apply in_remove in H1, H2; exact (AT1 c1 c2 (proj1 H1) (proj1 H2) N12).
  + intros c Hc HR; apply EqIn_In in HR; destruct HR as [c' [R Ic']].
    assert (ND' : NoDup a1').
    { constructor; [| apply NoDup_remove_gen, a1_nodup].
      intro H; apply in_remove in H; destruct H as [H _].
      destruct CS as (_ & _ & _ & _ & _ & AC & _); exact (m_not_C m (AC m a1 Ha1 H) eq_refl). }
    assert (Hc' := set_remove_in_inv _ _ _ _ Ic').
    assert (Ne0 : c <> []) by (intro E; assert (Le := pm_len _ _ _ M2 c (a1'_C2 c Hc)); rewrite E in Le; simpl in Le; lia).
    destruct (rot_share c c' R Ne0) as [d [I I']].
    rewrite <- (pm_uniq _ _ _ M2 c c' d (a1'_C2 c Hc) (a1'_C2 c' Hc') I I') in Ic'.
    exact (NoDup_set_remove_notin eq_listline_dec c a1' ND' Ic').
- exact OT.
Qed.

Theorem VX2 : PLCAvertex P2 L2 C2.
Proof. exact (pm_vertex _ _ _ PM2). Qed.

(** *** euler *)

Theorem EU2 : PLCAeuler P2 L2 C2 A2.
Proof.
destruct F_ends as [f1 [fm [F1 [F2 [EF1 [EF2 [Ey Ez]]]]]]].
assert (E1 := length_P' P L C F U n1 y z PM Hn1 R1 NDF f1 fm F1 EF1 Ey Ez).
assert (E2 := length_L' P L C F U n1 y z PM Hn1 R1 f1 fm Ey Ez UD).
assert (E3 := length_C' P L C U W n1 n2 y z PM Hn1 Hn2 Ne f1 fm Ey Ez).
assert (NDA : NoDup A) by exact (NoDup_A P L C A o CS).
assert (E4 : S (S (length (remove eq_listcircuit_dec [n2] (remove eq_listcircuit_dec a1 A)))) = length A).
{ rewrite (remove_length_in eq_listcircuit_dec [n2] _ (NoDup_remove_gen _ _ _ NDA) (in_in_remove _ _ (not_eq_sym a1_ne_n2) S2)).
  exact (remove_length_in eq_listcircuit_dec a1 A NDA Ha1). }
assert (EI : S (length (tl (map fst F))) = length F) by (rewrite EF1; simpl; rewrite length_map; reflexivity).
unfold PLCAeuler in *; unfold P2, L2, C2, A2; cbn [length].
unfold Area, Circuit, Line, Point in *; lia.
Qed.

(** *** connected：X の object を X' の object へ写して連結の導出を移す *)

Local Notation I := (tl (map fst F)).
Local Notation conn2 := (PLCAconnect P2 L2 C2 A2).

Definition phi (x : object) : object :=
  match x with
  | o_point p => if in_dec Nat.eq_dec p I then o_point y else o_point p
  | o_line l => if LIn_dec l F then o_point y else o_line l
  | o_circuit c => if eq_listline_dec c n1 then o_circuit m else if eq_listline_dec c n2 then o_circuit m else o_circuit c
  | o_area a => if eq_listcircuit_dec a a1 then o_area a1' else if eq_listcircuit_dec a [n2] then o_circuit m else o_area a
  end.

Lemma refl2 (v : object) : OIn P2 L2 C2 A2 v -> conn2 v v.
Proof. exact (PLCAconnectReflectivity P2 L2 C2 A2 o v CT2 CS2). Qed.

Lemma F_endpoints (f : Line) (p : Point) : In f F -> InPL p f -> p = y \/ p = z \/ In p I.
Proof.
intros Hf Hp; destruct (in_split _ _ Hf) as [A0 [B EF]].
assert (W' := Wk); rewrite EF in W'; destruct (walk_app_inv _ _ _ _ W') as [q [WA [Eq WB]]].
destruct Hp as [<- | <-].
- rewrite Eq. destruct A0 as [| a A0]; [left; simpl in WA; exact (eq_sym WA) |].
  right; right; rewrite EF; simpl; rewrite map_app; apply in_or_app; right; simpl; left; exact Eq.
- destruct B as [| b B]; [right; left; exact WB |].
  right; right; destruct WB as [Eb _]; rewrite <- Eb, EF.
  destruct A0 as [| a A0]; simpl; [now left |]. rewrite map_app; apply in_or_app; right; simpl; right; now left.
Qed.

Lemma pt_P (p : Point) (l : Line) : LIn l L -> InPL p l -> In p P.
Proof.
intros H Hp; apply LIn_cases in H; destruct H as [H | H]; [exact (pm_LP _ _ _ PM p l H Hp) |].
apply (pm_LP _ _ _ PM p _ H); destruct l; unfold InPL, reverse in *; simpl in *; tauto.
Qed.

Lemma y_notI : ~ In y I.
Proof.
destruct F_ends as [f1 [fm [F1 [F2 [EF1 [_ [Ey _]]]]]]].
assert (N := NDF); rewrite EF1 in N |- *; simpl in N |- *; apply NoDup_cons_iff in N; rewrite <- Ey; tauto.
Qed.

Lemma yz_P2 : In y P2 /\ In z P2.
Proof.
destruct F_ends as [f1 [fm [F1 [F2 [EF1 [EF2 [Ey Ez]]]]]]].
assert (HL1 : LIn f1 L) by exact (proj1 (proj1 (LIn_Lr P L C A o CS r f1) (FLr f1 ltac:(rewrite EF1; now left)))).
assert (HL2 : LIn fm L) by exact (proj1 (proj1 (LIn_Lr P L C A o CS r fm) (FLr fm ltac:(rewrite EF2; apply in_or_app; right; now left)))).
split; apply In_P'; split.
- rewrite <- Ey; apply (pt_P _ f1 HL1); left; reflexivity.
- exact y_notI.
- rewrite <- Ez; apply (pt_P _ fm HL2); right; reflexivity.
- exact Nz.
Qed.

Lemma gconn_conn2 (p q : Point) : gconn L2 p q -> In p P2 -> conn2 (o_point p) (o_point q).
Proof.
assert (M2 := PM2).
induction 1 as [p | p q' s He G IH]; intro Hp; [apply refl2; exact Hp |].
destruct He as [He | He].
- assert (Hq : In q' P2) by (apply (pm_LP _ _ _ M2 q' (p, q') He); right; reflexivity).
  apply (TRANS _ _ _ _ _ (o_line (p, q'))); [apply PLcon; [exact Hp | exact He | left; reflexivity] |].
  apply (TRANS _ _ _ _ _ (o_point q')); [apply SYMME, PLcon; [exact Hq | exact He | right; reflexivity] | apply IH, Hq].
- assert (Hq : In q' P2) by (apply (pm_LP _ _ _ M2 q' (q', p) He); left; reflexivity).
  apply (TRANS _ _ _ _ _ (o_line (q', p))); [apply PLcon; [exact Hp | exact He | right; reflexivity] |].
  apply (TRANS _ _ _ _ _ (o_point q')); [apply SYMME, PLcon; [exact Hq | exact He | left; reflexivity] | apply IH, Hq].
Qed.

Lemma zy2 : conn2 (o_point z) (o_point y).
Proof.
destruct F_ends as [f1 [fm [F1 [F2 [EF1 [EF2 [Ey Ez]]]]]]].
assert (Mk := ed_map _ _ _ _ _ _ _ _ _ _ D).
assert (Rz : rep P L z = r).
{ assert (H := proj1 (LIn_Lr P L C A o CS r fm) (FLr fm ltac:(rewrite EF2; apply in_or_app; right; now left))).
  rewrite <- Ez, (line_rep P L C A o CS fm (proj1 H)); exact (proj2 H). }
assert (Ry : rep P L y = r).
{ assert (H := proj1 (LIn_Lr P L C A o CS r f1) (FLr f1 ltac:(rewrite EF1; now left))). rewrite <- Ey; exact (proj2 H). }
assert (Gz : gconn (L' (Lr P L r) F) z y).
{ apply (mo_conn _ _ _ Mk); apply In_P'; (split; [apply In_Pr; split; [| assumption] |]).
  - exact (proj1 (proj1 (In_P' P F z) (proj2 yz_P2))).
  - exact Nz.
  - exact (proj1 (proj1 (In_P' P F y) (proj1 yz_P2))).
  - exact y_notI. }
apply gconn_conn2; [| exact (proj2 yz_P2)].
apply (gconn_mono (L' (Lr P L r) F)); [| exact Gz].
intros l Hl; apply In_L' in Hl; apply In_L'; split; [exact (proj1 (proj1 (In_Lr P L r l) (proj1 Hl))) | exact (proj2 Hl)].
Qed.

Lemma y_m2 : conn2 (o_point y) (o_circuit m).
Proof.
destruct F_ends as [f1 [fm [F1 [F2 [EF1 [EF2 [Ey Ez]]]]]]].
assert (M2 := PM2).
destruct (yz_on_m P L C F U W n1 n2 y z PM Hn1 Hn2 R1 R2 UWne f1 fm F1 F2 EF1 EF2 Ey Ez y (or_introl eq_refl)) as [d [Hd Hyd]].
assert (Hm : In m C2) by (apply In_C2; now left).
assert (HdL := pm_CL _ _ _ M2 m d Hm Hd).
destruct (LIn_cases _ _ HdL) as [X | X].
- apply (TRANS _ _ _ _ _ (o_line d)); [apply PLcon; [exact (proj1 yz_P2) | exact X | exact Hyd] |].
  apply LCcon; [exact X | exact Hm | apply In_LIn, Hd].
- apply (TRANS _ _ _ _ _ (o_line (reverse d))); [apply PLcon; [exact (proj1 yz_P2) | exact X | destruct d; unfold InPL, reverse in *; simpl in *; tauto] |].
  apply LCcon; [exact X | exact Hm | apply In_LIn_rev; rewrite reverse_reverse'; exact Hd].
Qed.

Lemma F_faces (l : Line) (c : Circuit) : LIn l F -> In c C -> LIn l c -> c = n1 \/ c = n2.
Proof.
intros HF Hc Hl.
assert (Hf : forall f, In f F -> In f n1) by (intros f H; apply in_n1, in_or_app; now left).
assert (Hr : forall f, In f F -> In (reverse f) n2) by (intros f H; apply in_n2, in_or_app; left; apply in_rll; rewrite reverse_reverse'; exact H).
apply LIn_cases in HF, Hl.
destruct HF as [HF | HF], Hl as [Hl | Hl].
- left; exact (uniqC _ _ _ Hc Hn1 Hl (Hf l HF)).
- right; apply (uniqC _ _ _ Hc Hn2 Hl); exact (Hr l HF).
- right; apply (uniqC _ _ _ Hc Hn2 Hl); rewrite <- (reverse_reverse' l); exact (Hr _ HF).
- left; exact (uniqC _ _ _ Hc Hn1 Hl (Hf _ HF)).
Qed.

Lemma surv_m (l : Line) : ~ LIn l F -> In l n1 \/ In l n2 -> In l m.
Proof.
intros N [X | X].
- apply (Permutation_in _ (RotPerm _ _ R1)) in X; apply in_app_or in X; destruct X as [X | X]; [exfalso; apply N, In_LIn, X |].
  apply in_or_app; now left.
- apply (Permutation_in _ (RotPerm _ _ R2)) in X; apply in_app_or in X; destruct X as [X | X]; [| apply in_or_app; now right].
  exfalso; apply N, In_LIn_rev, in_rll, X.
Qed.

Lemma phi_conn (x x' : object) : PLCAconnect P L C A x x' -> conn2 (phi x) (phi x').
Proof.
assert (CS' := CS); destruct CS' as (PL & LP & LC & CL & CA & AC & O1 & O2 & CC & AA & DP & DL & DC & DA).
assert (M2 := PM2).
induction 1 as [p l Hp Hl Hpl | l c Hl Hc Hlc | c a Hc Ha Hca | x x' _ IH | x x' x'' _ IH1 _ IH2]; simpl.
- destruct (LIn_dec l F) as [HF | HF].
  + destruct (in_dec Nat.eq_dec p I) as [_ | NI]; [apply refl2; exact (proj1 yz_P2) |].
    assert (Ex : exists f, In f F /\ InPL p f).
    { apply LIn_cases in HF; destruct HF as [X | X]; [exists l; tauto |].
      exists (reverse l); split; [exact X | destruct l; unfold InPL, reverse in *; simpl in *; tauto]. }
    destruct Ex as [f [Hf Hpf]]; destruct (F_endpoints f p Hf Hpf) as [-> | [-> | X]]; [apply refl2; exact (proj1 yz_P2) | exact zy2 | contradiction].
  + destruct (in_dec Nat.eq_dec p I) as [HI | NI]; [exfalso; exact (HF (Out p HI l Hl Hpl)) |].
    apply PLcon; [apply In_P'; tauto | apply In_L'; tauto | exact Hpl].
- destruct (LIn_dec l F) as [HF | HF].
  + destruct (F_faces l c HF Hc Hlc) as [-> | ->].
    * destruct (eq_listline_dec n1 n1) as [_ | X]; [exact y_m2 | congruence].
    * destruct (eq_listline_dec n2 n1) as [E | _]; [exfalso; exact (Ne (eq_sym E)) |].
      destruct (eq_listline_dec n2 n2) as [_ | X]; [exact y_m2 | congruence].
  + assert (Hl2 : In l L2) by (apply In_L'; tauto).
    assert (Gen : c = n1 \/ c = n2 -> conn2 (o_line l) (o_circuit m)).
    { intro E. apply LCcon; [exact Hl2 | apply In_C2; now left |].
      apply LIn_cases in Hlc; destruct Hlc as [X | X].
      - apply In_LIn, surv_m; [exact HF | destruct E; subst; tauto].
      - apply In_LIn_rev, surv_m; [intro Y; apply HF; rewrite <- (reverse_reverse' l); apply LIn_reverse, Y | destruct E; subst; tauto]. }
    destruct (eq_listline_dec c n1) as [E1 | N1]; [exact (Gen (or_introl E1)) |].
    destruct (eq_listline_dec c n2) as [E2 | N2]; [exact (Gen (or_intror E2)) |].
    apply LCcon; [exact Hl2 | apply In_C2; right; tauto | exact Hlc].
- destruct (eq_listline_dec c n1) as [E1 | N1].
  + subst c. rewrite (area_n1 a Ha Hca). destruct (eq_listcircuit_dec a1 a1) as [_ | X]; [| congruence].
    apply CAcon; [apply In_C2; now left | apply In_A2; now left | now left].
  + destruct (eq_listline_dec c n2) as [E2 | N2].
    * subst c. rewrite (area_n2 a Ha Hca). destruct (eq_listcircuit_dec [n2] a1) as [E | _]; [exfalso; exact (a1_ne_n2 (eq_sym E)) |].
      destruct (eq_listcircuit_dec [n2] [n2]) as [_ | X]; [| congruence].
      apply refl2; apply In_C2; now left.
    * assert (Hc2 : In c C2) by (apply In_C2; right; tauto).
      destruct (eq_listcircuit_dec a a1) as [-> | Na1].
      -- apply CAcon; [exact Hc2 | apply In_A2; now left | right; apply in_in_remove; assumption].
      -- destruct (eq_listcircuit_dec a [n2]) as [-> | Na2]; [exfalso; destruct Hca as [E | []]; congruence |].
         apply CAcon; [exact Hc2 | apply In_A2; right; tauto | exact Hca].
- apply SYMME, IH.
- exact (TRANS _ _ _ _ _ _ _ IH1 IH2).
Qed.

Theorem CN2 : PLCAconnected P2 L2 C2 A2.
Proof.
assert (Pre : forall v, OIn P2 L2 C2 A2 v -> exists x, OIn P L C A x /\ phi x = v).
{ intros [p | l | c | a] Hv; simpl in Hv.
  - apply In_P' in Hv; exists (o_point p); split; [exact (proj1 Hv) | simpl; destruct (in_dec Nat.eq_dec p I); [tauto | reflexivity]].
  - apply In_L' in Hv; exists (o_line l); split; [exact (proj1 Hv) | simpl; destruct (LIn_dec l F); [tauto | reflexivity]].
  - apply In_C2 in Hv; destruct Hv as [-> | [Hc [N1 N2]]].
    + exists (o_circuit n1); split; [exact Hn1 | simpl; destruct (eq_listline_dec n1 n1); [reflexivity | congruence]].
    + exists (o_circuit c); split; [exact Hc | simpl; destruct (eq_listline_dec c n1); [congruence |]; destruct (eq_listline_dec c n2); [congruence | reflexivity]].
  - apply In_A2 in Hv; destruct Hv as [-> | [Ha [N1 N2]]].
    + exists (o_area a1); split; [exact Ha1 | simpl; destruct (eq_listcircuit_dec a1 a1); [reflexivity | congruence]].
    + exists (o_area a); split; [exact Ha | simpl; destruct (eq_listcircuit_dec a a1); [congruence |]; destruct (eq_listcircuit_dec a [n2]); [congruence | reflexivity]]. }
intros v w Hv Hw; destruct (Pre v Hv) as [x [Hx <-]], (Pre w Hw) as [x' [Hx' <-]].
apply phi_conn, CN; assumption.
Qed.

(** 耳を外した式は平面性条件をすべて満たす *)
Theorem reduce_condition : PLCAplanarity_condition P2 L2 C2 A2 o.
Proof. exact (conj CT2 (conj CS2 (conj VX2 (conj CN2 EU2)))). Qed.

End Reduce.
