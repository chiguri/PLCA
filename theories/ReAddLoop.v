(** * B の段階 4：単純閉路の成分を足し戻す（add_loop）と、基底（single_loop）

    成分 r の Circuit が c0 と g の 2 つで、c0 は g を逆にたどったものの回転、g は同じ点を 2 度通らず成分の全 Line を通るとき：
    - g を (y, x) :: al の形に回すと、al は x から y への simplepath で、その点の列は成分の点の並べ替え、g の Line は成分の Line と対応する。 *)

From Stdlib Require Import List Relations Lia Permutation Arith.
From PLCA Require Import EqIn Rotate SetRemove PLCAobject PLCAtrail PLCApath PLCAconstraints PLCAconsistency.
From PLCA Require Import PLCAvertex PLCAplanar Graph MapEuler Split Ear Components Deepest EarDelete EarFace Removable.
From PLCA Require Import Stage3 Stage4 Reduce ReduceLoop PLCAeq2 ReAddBase ReAdd InductivePLCA.
Import ListNotations.

Section Cycle.

Variables (P : list Point) (L : list Line) (C : list Circuit) (A : list Area) (o : Circuit).
Hypothesis CT : PLCAconstraints L C A o.
Hypothesis CS : PLCAconsistency P L C A o.
Hypothesis VX : PLCAvertex P L C.

Variables (r : Point) (c0 g : Circuit).
Hypothesis Hg : In g (Cr P L C r).
Hypothesis NDg : NoDup (map fst g).
Hypothesis Covg : forall l, In l (Lr P L r) -> LIn l g.

Lemma PMc : PreMap P L C.
Proof. exact (plca_premap P L C A o CT CS VX). Qed.

Lemma HgC : In g C.
Proof. exact (proj1 (proj1 (In_Cr P L C r g) Hg)). Qed.

Lemma g_dart_rep (d : Line) : In d g -> rep P L (fst d) = r /\ rep P L (snd d) = r.
Proof.
intro Hd; destruct (circ_rep P L C A o CT CS g d HgC Hd) as [E1 E2].
rewrite E1, E2, (proj2 (proj1 (In_Cr P L C r g) Hg)); split; reflexivity.
Qed.

Lemma g_dart_L (d : Line) : In d g -> LIn d L.
Proof. intro Hd; exact (pm_CL _ _ _ PMc g d HgC Hd). Qed.

(** g の点は成分の点の並べ替え *)
Lemma perm_g_points : Permutation (map fst g) (Pr P L r).
Proof.
apply NoDup_Permutation; [exact NDg | apply NoDup_filter, (pm_NoDupP _ _ _ PMc) |].
intro p; rewrite In_Pr; split.
- intro H; apply in_map_iff in H; destruct H as [d [<- Hd]].
  split; [apply (pt_P P L C A o CT CS VX _ d (g_dart_L d Hd)); left; reflexivity | exact (proj1 (g_dart_rep d Hd))].
- intros [Hp Ep]; destruct (pm_PL _ _ _ PMc p Hp) as [l [Hl Hpl]].
  assert (HlK : In l (Lr P L r)).
  { apply In_Lr; split; [exact Hl |]. destruct Hpl as [<- | <-]; [exact Ep |].
    rewrite <- (line_rep P L C A o CS l (In_LIn _ _ Hl)); exact Ep. }
  assert (Ends : exists d, In d g /\ (p = fst d \/ p = snd d)).
  { destruct (LIn_cases _ _ (Covg l HlK)) as [X | X]; [exists l; split; [exact X | destruct Hpl; [left | right]; congruence] |].
    exists (reverse l); split; [exact X | destruct l; unfold InPL, reverse in *; simpl in *; destruct Hpl; [right | left]; congruence]. }
  destruct Ends as [d [Hd [-> | ->]]]; [apply in_map, Hd |].
  destruct (exists_next g d (pm_len _ _ _ PMc g HgC) Hd) as [d' Hn].
  rewrite (pm_closed _ _ _ PMc g d d' HgC Hn); apply in_map, (proj2 (cyc_next_in _ _ _ Hn)).
Qed.

(** g の Line は成分の Line と（向きを無視して）対応する *)
Definition cg (d : Line) : Line := if in_dec eq_dline_dec d L then d else reverse d.

Lemma cg_ul (d : Line) : eq_ul d (cg d).
Proof. unfold cg; destruct (in_dec eq_dline_dec d L); [constructor | constructor 2; reflexivity]. Qed.

Lemma listR_g : listR eq_ul g (Lr P L r).
Proof.
assert (TS := C_two_sided L C A o CT).
exists (map cg g); split.
- apply NoDup_Permutation; [apply NoDup_filter, (pm_NoDupL _ _ _ PMc) | |].
  + apply NoDup_map_inj_in_gen; [exact (pm_nodupc _ _ _ PMc g HgC) |].
    intros a b Ha Hb E. assert (U1 : eq_ul a (cg b)) by (rewrite <- E; apply cg_ul).
    assert (U := eq_ul_trans _ _ _ U1 (eq_ul_sym _ _ (cg_ul b))).
    apply eq_ul_cases in U; destruct U as [U | U]; [symmetry; exact U |].
    exfalso; apply (TS g a HgC Ha); rewrite <- U; exact Hb.
  + intro l; rewrite In_Lr, in_map_iff; split.
    * intros [Hl El]. destruct (LIn_cases _ _ (Covg l ltac:(apply In_Lr; tauto))) as [X | X].
      -- exists l; split; [unfold cg; destruct (in_dec eq_dline_dec l L); [reflexivity | contradiction] | exact X].
      -- exists (reverse l); split; [| exact X]. unfold cg; destruct (in_dec eq_dline_dec (reverse l) L) as [Y | _].
         ++ apply (pm_ulL _ _ _ PMc _ _ Y Hl); constructor 2; apply reverse_reverse'.
         ++ apply reverse_reverse'.
    * intros [d [<- Hd]]; split.
      -- unfold cg; destruct (in_dec eq_dline_dec d L) as [Y | N]; [exact Y |].
         destruct (LIn_cases _ _ (g_dart_L d Hd)); [contradiction | assumption].
      -- assert (E := g_dart_rep d Hd). unfold cg; destruct (in_dec eq_dline_dec d L); [exact (proj1 E) | destruct d; exact (proj2 E)].
- clear. induction g as [| d g' IH]; simpl; constructor; [apply cg_ul | exact IH].
Qed.

(** g を (y, x) :: al の形に回すと、al は x から y への simplepath *)
Lemma g_path : exists y x al, g = (y, x) :: al /\ simplepath x y (map fst al ++ [y]) al /\ x <> y /\ 2 <= length al /\
  Permutation (map fst al ++ [y]) (map fst g).
Proof.
destruct (list_case g) as [E | [d [al Eg]]]; [exfalso; assert (Le := pm_len _ _ _ PMc g HgC); rewrite E in Le; simpl in Le; lia |].
destruct d as [y x].
assert (Hd : In (y, x) g) by (rewrite Eg; now left).
assert (Nxy : x <> y) by (intro E; apply (NL P L C A o CT CS VX (y, x) (g_dart_L _ Hd)); simpl; congruence).
assert (Len : 3 <= length g) by (destruct (circ_trail L C A o CT g HgC) as [_ [_ [_ Le]]]; exact Le).
assert (Nal : al <> []) by (intro E; rewrite Eg, E in Len; simpl in Len; lia).
assert (Wal : walk x al y).
{ change x with (snd (y, x)); change y with (fst (y, x)) at 2.
  apply (closed_rest_walk g); [intros u v H; exact (pm_closed _ _ _ PMc g u v HgC H) | rewrite Eg; constructor | exact Nal]. }
assert (Pm : Permutation (map fst al ++ [y]) (map fst g)) by (rewrite Eg; simpl; apply Permutation_sym, Permutation_cons_append).
exists y, x, al; split; [exact Eg |]; split; [| split; [exact Nxy | split; [rewrite Eg in Len; simpl in Len; unfold Line, Point in *; lia | exact Pm]]].
apply walk_simplepath; [exact Wal | exact (Permutation_NoDup (Permutation_sym Pm) NDg)].
Qed.

End Cycle.

(** ** add_loop で足し戻す *)

Section ReAddLoop.

Variables (P : list Point) (L : list Line) (C : list Circuit) (A : list Area) (o : Circuit).
Hypothesis CT : PLCAconstraints L C A o.
Hypothesis CS : PLCAconsistency P L C A o.
Hypothesis VX : PLCAvertex P L C.

Variables (r : Point) (c0 g : Circuit) (a0 : Area).
Hypothesis Hc0 : In c0 (Cr P L C r).
Hypothesis Hg : In g (Cr P L C r).
Hypothesis Ncg : c0 <> g.
Hypothesis Sg : In [g] A.
Hypothesis Ha0 : In a0 A.
Hypothesis I0 : In c0 a0.
Hypothesis NDg : NoDup (map fst g).
Hypothesis Covg : forall l, In l (Lr P L r) -> LIn l g.
Hypothesis Rc0 : Rot c0 (reverse_linelist g).

Theorem readd_loop (P' : list Point) (L' : list Line) (C' : list Circuit) (A' : list Area) (o' : Circuit) :
  I P' L' C' A' o' ->
  PLCAeq2 P' L' C' A' o' (P3 P L r) (L3 P L r) (C3 C c0 g) (A3 A c0 g a0) o ->
  exists P0 L0 C0 A0 o0, I P0 L0 C0 A0 o0 /\ PLCAeq2 P0 L0 C0 A0 o0 P L C A o.
Proof.
intros HI HE.
assert (CS' := CS); destruct CS' as (PL & LP & LC & CL & CA & AC & O1 & O2 & CC & AA & DP & DL & DC & DA).
destruct HE as (PmP & RL & RC & AR & Ro).
destruct (listR_in_r _ A' (A3 A c0 g a0) (a0' c0 a0) AR ltac:(left; reflexivity)) as [a' [A1 [A1' [Ha' [Ra' [PA [PA2 RA]]]]]]].
destruct (g_path P L C A o CT CS VX r g Hg NDg) as [y [x [al [Eg [SP [Nxy [Len Pm]]]]]]].
assert (HgC : In g C) by exact (proj1 (proj1 (In_Cr P L C r g) Hg)).
assert (Hc0C : In c0 C) by exact (proj1 (proj1 (In_Cr P L C r c0) Hc0)).
assert (PmG := perm_g_points P L C A o CT CS VX r g Hg NDg Covg).
assert (Fresh : forall p, In p (map fst al ++ [y]) -> ~ In p P').
{ intros p Hp Hp'. apply (Permutation_in _ PmP), In_P3 in Hp'.
  apply (Permutation_in _ Pm), (Permutation_in _ PmG), In_Pr in Hp. tauto. }
assert (Y := add_loop P' L' C' A' o' a' x y (map fst al ++ [y]) al HI Ha' SP Nxy Len Fresh).
rewrite <- Eg in Y.
eexists; eexists; eexists; eexists; eexists; split; [exact Y |].
split; [| split; [| split; [| split]]].
- (* P *)
  eapply Permutation_trans; [apply Permutation_app; [exact (Permutation_trans Pm PmG) | exact PmP] |].
  eapply Permutation_trans; [| apply Permutation_sym, (filter_split_perm (fun p => Nat.eqb (rep P L p) r) P)].
  reflexivity.
- (* L *)
  change ((y, x) :: al ++ L') with (((y, x) :: al) ++ L'); rewrite <- Eg.
  apply (listR_perm_r _ _ (Lr P L r ++ L3 P L r)); [apply listR_app; [exact (listR_g P L C A o CT CS VX r g Hg Covg) | exact RL] |].
  apply Permutation_sym, (filter_split_perm (fun l => Nat.eqb (rep P L (fst l)) r) L).
- (* C *)
  assert (NDC := NoDup_C P L C A o CS).
  eapply listR_perm_r; [| apply Permutation_sym].
  + apply (listR_cons _ g g); [constructor | apply (listR_cons _ _ c0); [apply Rot_sym, Rc0 | exact RC]].
  + eapply Permutation_trans; [apply (perm_remove_cons eq_listline_dec c0 C NDC Hc0C) |].
    eapply Permutation_trans; [apply perm_skip, (perm_remove_cons eq_listline_dec g _ (NoDup_remove_gen _ _ _ NDC) (in_in_remove _ _ (not_eq_sym Ncg) HgC)) |].
    apply perm_swap.
- (* A *)
  assert (NDA := NoDup_A P L C A o CS).
  eapply listR_perm_r; [| apply Permutation_sym].
  + apply listR_cons; [apply listR_cons; [constructor | apply listR_nil] |].
    apply listR_cons; [| apply (listR_perm_l _ A1); [apply (listR_perm_r _ _ A1'); [exact RA | apply (Permutation_cons_inv (a := a0' c0 a0)); exact (Permutation_sym PA2)] | apply Permutation_sym, perm_set_remove_cons, PA]].
    apply (listR_perm_r _ _ (c0 :: a0' c0 a0)); [apply listR_cons; [apply Rot_sym, Rc0 | exact Ra'] |].
    apply Permutation_sym, perm_remove_cons; [exact (a1_nodup L C A o CT a0 Ha0) | exact I0].
  + assert (Na0g : a0 <> [g]) by (intro E; rewrite E in I0; destruct I0 as [X | []]; exact (Ncg (eq_sym X))).
    eapply Permutation_trans; [apply (perm_remove_cons eq_listcircuit_dec a0 A NDA Ha0) |].
    eapply Permutation_trans; [apply perm_skip, (perm_remove_cons eq_listcircuit_dec [g] _ (NoDup_remove_gen _ _ _ NDA) (in_in_remove _ _ (not_eq_sym Na0g) Sg)) |].
    apply perm_swap.
- exact Ro.
Qed.

End ReAddLoop.

(** ** 基底：成分が 1 つで単純閉路なら single_loop と同値 *)

Lemma filter_all_true {X : Type} (f : X -> bool) (l : list X) : (forall x, In x l -> f x = true) -> filter f l = l.
Proof. induction l as [| a l IH]; intro H; simpl; [reflexivity |]; rewrite (H a (or_introl eq_refl)), IH; [reflexivity | intros; apply H; now right]. Qed.

Section Base.

Variables (P : list Point) (L : list Line) (C : list Circuit) (A : list Area) (o : Circuit).
Hypothesis CT : PLCAconstraints L C A o.
Hypothesis CS : PLCAconsistency P L C A o.
Hypothesis VX : PLCAvertex P L C.
Hypothesis CN : PLCAconnected P L C A.

Variables (r : Point) (g : Circuit).
Hypothesis Hr : In r (R P L).
Hypothesis Ho : In o (Cr P L C r).
Hypothesis Hg : In g (Cr P L C r).
Hypothesis Nog : g <> o.
Hypothesis Two : forall c, In c (Cr P L C r) -> c = o \/ c = g.
Hypothesis Sole : forall c, In c (Cr P L C r) -> c <> o -> sole A c.
Hypothesis NDg : NoDup (map fst g).
Hypothesis Covg : forall l, In l (Lr P L r) -> LIn l g.
Hypothesis Ro : Rot o (reverse_linelist g).

Theorem base_loop : exists P0 L0 C0 A0 o0, I P0 L0 C0 A0 o0 /\ PLCAeq2 P0 L0 C0 A0 o0 P L C A o.
Proof.
assert (CS' := CS); destruct CS' as (PL & LP & LC & CL & CA & AC & O1 & O2 & CC & AA & DP & DL & DC & DA).
assert (All := world_all P L C A o CT CS CN r Hr Sole).
assert (EP : Pr P L r = P) by (apply filter_all_true; intros p Hp; apply Nat.eqb_eq, All, Hp).
assert (EL : Lr P L r = L).
{ apply filter_all_true; intros l Hl; apply Nat.eqb_eq, All, (pt_P P L C A o CT CS VX _ l (In_LIn _ _ Hl)); left; reflexivity. }
assert (HgC : In g C) by exact (proj1 (proj1 (In_Cr P L C r g) Hg)).
assert (InCr : forall c, In c C -> In c (Cr P L C r)) by (intros c Hc; apply In_Cr; split; [exact Hc | apply All, (cpt_in P L C A o CT CS c Hc)]).
destruct (g_path P L C A o CT CS VX r g Hg NDg) as [y [x [al [Eg [SP [Nxy [Len Pm]]]]]]].
assert (Y := single_loop (map fst al ++ [y]) al x y SP Nxy Len).
rewrite <- Eg in Y.
eexists; eexists; eexists; eexists; eexists; split; [exact Y |].
split; [| split; [| split; [| split]]].
- rewrite <- EP; exact (Permutation_trans Pm (perm_g_points P L C A o CT CS VX r g Hg NDg Covg)).
- rewrite <- EL; exact (listR_g P L C A o CT CS VX r g Hg Covg).
- apply (listR_perm_r _ _ [g; o]); [apply listR_cons; [constructor | apply listR_cons; [apply Rot_sym, Ro | apply listR_nil]] |].
  apply NoDup_Permutation; [constructor; [intros [E | []]; exact (Nog (eq_sym E)) | constructor; [intros [] | constructor]] | exact (NoDup_C P L C A o CS) |].
  intro c; split; [intros [<- | [<- | []]]; assumption |].
  intro Hc; destruct (Two c (InCr c Hc)) as [-> | ->]; [right; now left | now left].
- assert (Ag : forall a, In a A -> a = [g]).
  { intros a Ha. assert (Sub : forall c, In c a -> c = g).
    { intros c Hc; destruct (Two c (InCr c (AC c a Ha Hc))) as [-> | ->]; [exfalso; exact (o_not_in_area P L C A o CS a Ha Hc) | reflexivity]. }
    assert (NDa := a1_nodup L C A o CT a Ha).
    destruct CT as (_ & _ & AT & _); destruct (AT a Ha) as [_ [_ La]].
    destruct a as [| c1 [| c2 a']]; [simpl in La; lia | rewrite (Sub c1 (or_introl eq_refl)); reflexivity |].
    exfalso; apply NoDup_cons_iff in NDa; apply (proj1 NDa); rewrite (Sub c1 (or_introl eq_refl)), <- (Sub c2 (or_intror (or_introl eq_refl))); now left. }
  assert (Sg : In [g] A) by exact (Sole g Hg Nog).
  apply (listR_perm_r _ _ [[g]]); [apply listR_cons; [apply listR_cons; [constructor | apply listR_nil] | apply listR_nil] |].
  apply NoDup_Permutation; [constructor; [intros [] | constructor] | exact (NoDup_A P L C A o CS) |].
  intro a; split; [intros [<- | []]; exact Sg |]. intro Ha; left; symmetry; exact (Ag a Ha).
- apply Rot_sym, Ro.
Qed.

End Base.
