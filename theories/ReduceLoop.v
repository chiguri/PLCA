(** * B の段階 4：単純閉路の成分をまるごと外した式が条件と euler を満たす（add_loop の逆）

    成分 r の Circuit がちょうど c0 と g の 2 つで、g は単独（[g] ∈ A）、c0 は Area a0 に属し単独でない（a0 ≠ [c0]）、
    |Pr r| = |Lr r| のとき、
    X'' = (P − Pr r, L − Lr r, C − {c0, g}, A3, o)、A3 = (a0 − c0) :: (A − {a0, [g]})。 *)

From Stdlib Require Import List Relations Lia Permutation Arith.
From PLCA Require Import EqIn Rotate SetRemove PLCAobject PLCAtrail PLCAconstraints PLCAconsistency.
From PLCA Require Import PLCAvertex PLCAplanar Graph MapEuler Components Deepest Stage4 EarDelete Reduce.
Import ListNotations.

Lemma length_filter_split {X : Type} (f : X -> bool) (l : list X) :
  length (filter f l) + length (filter (fun x => negb (f x)) l) = length l.
Proof. induction l as [| a l IH]; simpl; [reflexivity |]; destruct (f a); simpl; lia. Qed.

Section ReduceLoop.

Variables (P : list Point) (L : list Line) (C : list Circuit) (A : list Area) (o : Circuit).
Hypothesis CT : PLCAconstraints L C A o.
Hypothesis CS : PLCAconsistency P L C A o.
Hypothesis VX : PLCAvertex P L C.
Hypothesis CN : PLCAconnected P L C A.
Hypothesis EU : PLCAeuler P L C A.

Variables (r : Point) (c0 g : Circuit) (a0 : Area).
Hypothesis Two : forall c, In c (Cr P L C r) -> c = c0 \/ c = g.
Hypothesis Hc0 : In c0 (Cr P L C r).
Hypothesis Hg : In g (Cr P L C r).
Hypothesis Ncg : c0 <> g.
Hypothesis Sg : In [g] A.
Hypothesis Ha0 : In a0 A.
Hypothesis I0 : In c0 a0.
Hypothesis Na0 : a0 <> [c0].
Hypothesis PL_eq : length (Pr P L r) = length (Lr P L r).

Ltac getCS := destruct CS as (PL & LP & LC & CL & CA & AC & O1 & O2 & CC & AA & DP & DL & DC & DA).

Notation rep := (rep P L).

Definition P3 : list Point := filter (fun p => negb (Nat.eqb (rep p) r)) P.
Definition L3 : list Line := filter (fun l => negb (Nat.eqb (rep (fst l)) r)) L.
Definition C3 : list Circuit := remove eq_listline_dec g (remove eq_listline_dec c0 C).
Definition a0' : Area := remove eq_listline_dec c0 a0.
Definition A3 : list Area := a0' :: remove eq_listcircuit_dec [g] (remove eq_listcircuit_dec a0 A).

Lemma In_P3 (p : Point) : In p P3 <-> In p P /\ rep p <> r.
Proof. unfold P3; rewrite filter_In, Bool.negb_true_iff, Nat.eqb_neq; tauto. Qed.
Lemma In_L3 (l : Line) : In l L3 <-> In l L /\ rep (fst l) <> r.
Proof. unfold L3; rewrite filter_In, Bool.negb_true_iff, Nat.eqb_neq; tauto. Qed.
Lemma In_C3 (c : Circuit) : In c C3 <-> In c C /\ c <> c0 /\ c <> g.
Proof.
unfold C3; split; [intro H; apply in_remove in H; destruct H as [H N]; apply in_remove in H; tauto |].
intros [H [N1 N2]]; apply in_in_remove; auto; apply in_in_remove; auto.
Qed.

Lemma Hc0C : In c0 C.
Proof. exact (proj1 (proj1 (In_Cr P L C r c0) Hc0)). Qed.
Lemma HgC : In g C.
Proof. exact (proj1 (proj1 (In_Cr P L C r g) Hg)). Qed.

Lemma a0_ne_g : a0 <> [g].
Proof. intro E; rewrite E in I0; destruct I0 as [X | []]; exact (Ncg (eq_sym X)). Qed.

Lemma In_A3 (a : Area) : In a A3 <-> a = a0' \/ (In a A /\ a <> a0 /\ a <> [g]).
Proof.
unfold A3; simpl; split.
- intros [E | H]; [left; congruence | right; apply in_remove in H; destruct H as [H N2]; apply in_remove in H; tauto].
- intros [E | [H [N1 N2]]]; [left; congruence | right; apply in_in_remove; auto; apply in_in_remove; auto].
Qed.

Lemma area_c0 (a : Area) : In a A -> In c0 a -> a = a0.
Proof. getCS; intros Ha Hn; exact (AA c0 a a0 Ha Ha0 Hn I0). Qed.
Lemma area_g (a : Area) : In a A -> In g a -> a = [g].
Proof. getCS; intros Ha Hn; exact (AA g a [g] Ha Sg Hn (or_introl eq_refl)). Qed.

Lemma o_not_c0 : o <> c0.
Proof. intro E; apply (o_not_in_area P L C A o CS a0 Ha0); rewrite E; exact I0. Qed.
Lemma o_not_g : o <> g.
Proof. intro E; apply (o_not_in_area P L C A o CS [g] Sg); rewrite E; now left. Qed.

(** 成分 r の Circuit とそれ以外 *)
Lemma circ_r (c : Circuit) : In c C -> (rep (cpt c) = r <-> c = c0 \/ c = g).
Proof.
intro Hc; split; [intro E; apply Two, In_Cr; tauto |].
intros [-> | ->]; [exact (proj2 (proj1 (In_Cr P L C r c0) Hc0)) | exact (proj2 (proj1 (In_Cr P L C r g) Hg))].
Qed.

Lemma dart_rep (c : Circuit) (d : Line) : In c C -> In d c -> rep (fst d) = rep (cpt c) /\ rep (snd d) = rep (cpt c).
Proof. exact (circ_rep P L C A o CT CS c d). Qed.

Lemma LIn_L3 (d : Line) : LIn d L3 <-> LIn d L /\ rep (fst d) <> r.
Proof.
split.
- intro H; apply LIn_cases in H; destruct H as [H | H]; apply In_L3 in H; destruct H as [H N].
  + split; [apply In_LIn, H | exact N].
  + split; [apply In_LIn_rev, H |]. assert (HL : LIn d L) by (apply In_LIn_rev, H).
    rewrite <- (line_rep P L C A o CS d HL); destruct d; exact N.
- intros [H N]; assert (H' := H); apply LIn_cases in H'; destruct H' as [X | X].
  + apply In_LIn, In_L3; tauto.
  + apply In_LIn_rev, In_L3; split; [exact X |]. rewrite <- (line_rep P L C A o CS d H) in N; destruct d; exact N.
Qed.

Lemma a0'_sub (c : Circuit) : In c a0' -> In c a0 /\ c <> c0.
Proof. intro H; unfold a0' in H; apply in_remove in H; exact H. Qed.

Lemma a0'_ne : exists c, In c a0'.
Proof.
destruct CT as (_ & _ & AT & _); destruct (AT a0 Ha0) as [_ [D' La]].
destruct a0 as [| c1 [| c2 a]] eqn:E; [simpl in La; lia | |].
- exfalso; destruct I0 as [X | []]; subst c1; exact (Na0 eq_refl).
- assert (N12 : c1 <> c2).
  { intro X; subst c2; apply (D' c1 (or_introl eq_refl)); simpl.
    destruct (eq_listline_dec c1 c1) as [_ | X]; [left; constructor | congruence]. }
  destruct (eq_listline_dec c1 c0) as [-> | N1].
  + exists c2; unfold a0'; rewrite E; simpl; destruct (eq_listline_dec c0 c0) as [_ | X]; [| congruence].
    destruct (eq_listline_dec c0 c2) as [X | _]; [congruence | now left].
  + exists c1; unfold a0'; rewrite E; simpl; destruct (eq_listline_dec c0 c1) as [X | _]; [congruence | now left].
Qed.

(** *** consistency と constraints *)

Theorem CS3 : PLCAconsistency P3 L3 C3 A3 o.
Proof.
assert (CS' := CS); destruct CS' as (PL & LP & LC & CL & CA & AC & O1 & O2 & CC & AA & DP & DL & DC & DA).
assert (NDA : NoDup A) by exact (NoDup_A P L C A o CS).
assert (AC3 : forall c a, In a A3 -> In c a -> In c C3).
{ intros c a Ha Hc; apply In_A3 in Ha; apply In_C3.
  destruct Ha as [-> | [Ha [N1 N2]]].
  - destruct (a0'_sub c Hc) as [H N]; split; [exact (AC c a0 Ha0 H) |]; split; [exact N |].
    intro E; subst c; exact (a0_ne_g (area_g a0 Ha0 H)).
  - split; [exact (AC c a Ha Hc) |]; split; intro E; subst c; [exact (N1 (area_c0 a Ha Hc)) | exact (N2 (area_g a Ha Hc))]. }
assert (AA3 : forall c a a', In a A3 -> In a' A3 -> In c a -> In c a' -> a = a').
{ assert (Half : forall c a', In a' A /\ a' <> a0 /\ a' <> [g] -> In c a0' -> In c a' -> False).
  { intros c a' [Ha' [N1 N2]] Hc Hc'. destruct (a0'_sub c Hc) as [H _]. exact (N1 (AA c a' a0 Ha' Ha0 Hc' H)). }
  intros c a a' Ha Ha' Hc Hc'; apply In_A3 in Ha, Ha'.
  destruct Ha as [-> | Ha], Ha' as [-> | Ha']; [reflexivity | exfalso; exact (Half c a' Ha' Hc Hc') | exfalso; exact (Half c a Ha Hc' Hc) |].
  exact (AA c a a' (proj1 Ha) (proj1 Ha') Hc Hc'). }
assert (NDA3 : NoDup A3).
{ unfold A3; constructor; [| apply NoDup_remove_gen, NoDup_remove_gen, NDA].
  intro H; apply in_remove in H; destruct H as [H N2]; apply in_remove in H; destruct H as [H N1].
  destruct a0'_ne as [c Hc]. apply N1, (AA c a0' a0 H Ha0 Hc (proj1 (a0'_sub c Hc))). }
assert (PM := plca_premap P L C A o CT CS VX).
repeat split.
- intros p Hp; apply In_P3 in Hp; destruct Hp as [Hp N].
  destruct (PL p Hp) as [l [Hl Hpl]]; exists l; split; [| exact Hpl].
  apply In_L3; split; [exact Hl |]. destruct Hpl as [<- | <-]; [exact N |].
  rewrite <- (line_rep P L C A o CS l (In_LIn _ _ Hl)); exact N.
- intros p l Hl Hpl; apply In_L3 in Hl; destruct Hl as [Hl N]; apply In_P3; split; [exact (LP p l Hl Hpl) |].
  destruct Hpl as [<- | <-]; [exact N | rewrite (line_rep P L C A o CS l (In_LIn _ _ Hl)); exact N].
- intros l Hl; apply LIn_L3 in Hl; destruct Hl as [Hl N].
  destruct (LC l Hl) as [c [Il Hc]]; exists c; split; [exact Il |].
  apply In_C3; split; [exact Hc |].
  assert (E := proj1 (dart_rep c l Hc Il)).
  split; intro X; subst c; apply N; rewrite E; apply circ_r; [exact Hc0C | now left | exact HgC | now right].
- intros l c Hc Hl; apply In_C3 in Hc; destruct Hc as [Hc [N1 N2]].
  apply LIn_L3; split; [exact (CL l c Hc Hl) |].
  rewrite (proj1 (dart_rep c l Hc Hl)); intro E; apply (circ_r c Hc) in E; tauto.
- intros c Hc No; apply In_C3 in Hc; destruct Hc as [Hc [N1 N2]].
  destruct (CA c Hc No) as [a [Ica Ha]].
  destruct (eq_listcircuit_dec a a0) as [-> | Na].
  + exists a0'; split; [unfold a0'; apply in_in_remove; assumption | apply In_A3; now left].
  + exists a; split; [exact Ica |]; apply In_A3; right; split; [exact Ha |]; split; [exact Na |].
    intro E; subst a; destruct Ica as [E | []]; congruence.
- intros c a Ha Hc; exact (AC3 c a Ha Hc).
- apply In_C3; split; [exact O1 |]; split; [exact o_not_c0 | exact o_not_g].
- intros a Ha Ho; apply In_A3 in Ha; destruct Ha as [-> | [Ha _]]; [| exact (O2 a Ha Ho)].
  apply (O2 a0 Ha0), (eqin_remove_inv _ eq_listline_dec c0 o a0 Ho).
- intros l c1 c2 H1 H2; apply In_C3 in H1, H2; apply CC; tauto.
- exact AA3.
- intros p _; apply (NoDup_set_remove_notin eq_point_dec p P3), NoDup_filter, (pm_NoDupP _ _ _ PM).
- intros l Hl HL; apply LIn_cases in HL.
  assert (N := NoDup_filter (fun l => negb (Nat.eqb (rep (fst l)) r)) (pm_NoDupL _ _ _ PM)); fold L3 in N.
  destruct HL as [X | X]; apply (NoDup_set_remove_notin eq_dline_dec l L3 N); [exact X |].
  assert (H1 := proj1 (proj1 (In_L3 _) (set_remove_in_inv _ _ _ _ X))); assert (H2 := proj1 (proj1 (In_L3 _) Hl)).
  rewrite (pm_ulL _ _ _ PM _ _ H1 H2 ltac:(constructor 2; apply reverse_reverse')) in X; exact X.
- intros c Hc HR; apply EqIn_In in HR; destruct HR as [c' [R Ic']].
  assert (ND3 : NoDup C3) by (apply NoDup_remove_gen, NoDup_remove_gen, (pm_NoDupC _ _ _ PM)).
  assert (Hc' := set_remove_in_inv _ _ _ _ Ic').
  assert (HcC := proj1 (proj1 (In_C3 c) Hc)); assert (Hc'C := proj1 (proj1 (In_C3 c') Hc')).
  assert (Ne0 : c <> []) by (intro E; assert (Le := pm_len _ _ _ PM c HcC); rewrite E in Le; simpl in Le; lia).
  destruct (rot_share c c' R Ne0) as [d [I I']].
  rewrite <- (pm_uniq _ _ _ PM c c' d HcC Hc'C I I') in Ic'.
  exact (NoDup_set_remove_notin eq_listline_dec c C3 ND3 Ic').
- intros a Ha HA; apply (NoDup_set_remove_notin eq_listcircuit_dec a A3 NDA3).
  apply EqIn_In in HA; destruct HA as [a' [E Ia']].
  assert (Ha' := set_remove_in_inv _ _ _ _ Ia').
  assert (Hne : exists c, In c a).
  { apply In_A3 in Ha; destruct Ha as [-> | [Ha _]]; [exact a0'_ne |].
    destruct CT as (_ & _ & AT & _); destruct (AT a Ha) as [_ [_ La]]; destruct a as [| c a1]; [simpl in La; lia | exists c; now left]. }
  destruct Hne as [c Hc]. destruct (eq_area_circ a a' E c Hc) as [c' [Hc' R]].
  assert (HcC := proj1 (proj1 (In_C3 c) (AC3 c a Ha Hc))); assert (Hc'C := proj1 (proj1 (In_C3 c') (AC3 c' a' Ha' Hc'))).
  assert (Ne0 : c <> []) by (intro E0; assert (Le := pm_len _ _ _ PM c HcC); rewrite E0 in Le; simpl in Le; lia).
  destruct (rot_share c c' R Ne0) as [d [I I']].
  rewrite <- (pm_uniq _ _ _ PM c c' d HcC Hc'C I I') in Hc'.
  rewrite <- (AA3 c a a' Ha Ha' Hc Hc') in Ia'; exact Ia'.
Qed.

Theorem CT3 : PLCAconstraints L3 C3 A3 o.
Proof.
destruct CT as (LT & CTc & AT & OT).
split; [| split; [| split]].
- intros l Hl; apply In_L3 in Hl; exact (LT l (proj1 Hl)).
- intros c Hc; apply In_C3 in Hc; exact (CTc c (proj1 Hc)).
- intros a Ha; apply In_A3 in Ha; destruct Ha as [-> | [Ha _]]; [| exact (AT a Ha)].
  destruct (AT a0 Ha0) as [AT1 [AT2 AT3]].
  split; [| split].
  + intros c1 c2 H1 H2 N; apply a0'_sub in H1, H2; exact (AT1 c1 c2 (proj1 H1) (proj1 H2) N).
  + intros c Hc HR; destruct (a0'_sub c Hc) as [H N].
    apply (AT2 c H). unfold a0' in HR.
    assert (Gen : forall K, EqIn Rot c (set_remove eq_listline_dec c (remove eq_listline_dec c0 K)) -> EqIn Rot c (set_remove eq_listline_dec c K)).
    { clear - N. induction K as [| x K IH]; simpl; [tauto |].
      destruct (eq_listline_dec c0 x) as [<- | Nx].
      - destruct (eq_listline_dec c c0) as [X | _]; [congruence |]. intro H; right; exact (IH H).
      - simpl. destruct (eq_listline_dec c x) as [<- | Ncx]; [intro H; exact (eqin_remove_inv _ eq_listline_dec c0 c K H) |].
        simpl; intros [H | H]; [now left | right; exact (IH H)]. }
    exact (Gen a0 HR).
  + destruct a0'_ne as [c Hc]; destruct a0' as [| x l]; [destruct Hc | simpl; lia].
- exact OT.
Qed.

(** *** vertex *)

Theorem VX3 : PLCAvertex P3 L3 C3.
Proof.
intros p d d' Hp [Ed Hd] [Ed' Hd'].
apply In_P3 in Hp; apply LIn_L3 in Hd, Hd'.
assert (R := VX p d d' (proj1 Hp) (conj Ed (proj1 Hd)) (conj Ed' (proj1 Hd'))).
assert (Inv : rep (fst d) <> r) by (rewrite Ed; exact (proj2 Hp)).
clear Ed Hd Ed' Hd' Hp. apply clos_rt_rt1n in R.
induction R as [x | x z w S R IH]; [apply rt_refl |].
destruct (next_around_rep P L C A o CT CS x z S) as [c [Hc [Nx [E1 E2]]]].
assert (Hc3 : In c C3).
{ apply In_C3; split; [exact Hc |]. rewrite E1 in Inv.
  split; intro X; subst c; apply Inv, circ_r; [exact Hc0C | now left | exact HgC | now right]. }
apply (rt_trans _ _ _ z); [apply rt_step; exists c; split; assumption |].
apply IH; rewrite E2, <- E1; exact Inv.
Qed.

(** *** euler *)

Theorem EU3 : PLCAeuler P3 L3 C3 A3.
Proof.
assert (E1 := length_filter_split (fun p => Nat.eqb (rep p) r) P).
assert (E2 := length_filter_split (fun l => Nat.eqb (rep (fst l)) r) L).
assert (NDC : NoDup C) by exact (NoDup_C P L C A o CS).
assert (E3 : S (S (length C3)) = length C).
{ unfold C3. rewrite (remove_length_in eq_listline_dec g _ (NoDup_remove_gen _ _ _ NDC) (in_in_remove _ _ (not_eq_sym Ncg) HgC)).
  exact (remove_length_in eq_listline_dec c0 C NDC Hc0C). }
assert (NDA : NoDup A) by exact (NoDup_A P L C A o CS).
assert (E4 : S (S (length (remove eq_listcircuit_dec [g] (remove eq_listcircuit_dec a0 A)))) = length A).
{ rewrite (remove_length_in eq_listcircuit_dec [g] _ (NoDup_remove_gen _ _ _ NDA) (in_in_remove _ _ (not_eq_sym a0_ne_g) Sg)).
  exact (remove_length_in eq_listcircuit_dec a0 A NDA Ha0). }
unfold PLCAeuler, Pr, Lr in *; unfold P3, L3, A3; cbn [length].
unfold Area, Circuit, Line, Point in *; lia.
Qed.

(** *** connected *)

Local Notation conn3 := (PLCAconnect P3 L3 C3 A3).

Definition phi3 (x : object) : object :=
  match x with
  | o_point p => if Nat.eq_dec (rep p) r then o_area a0' else o_point p
  | o_line l => if Nat.eq_dec (rep (fst l)) r then o_area a0' else o_line l
  | o_circuit c => if eq_listline_dec c c0 then o_area a0' else if eq_listline_dec c g then o_area a0' else o_circuit c
  | o_area a => if eq_listcircuit_dec a a0 then o_area a0' else if eq_listcircuit_dec a [g] then o_area a0' else o_area a
  end.

Lemma refl_a0' : conn3 (o_area a0') (o_area a0').
Proof. apply (PLCAconnectReflectivity P3 L3 C3 A3 o _ CT3 CS3); simpl; apply In_A3; now left. Qed.

Lemma phi3_conn (x x' : object) : PLCAconnect P L C A x x' -> conn3 (phi3 x) (phi3 x').
Proof.
assert (CS' := CS); destruct CS' as (PL & LP & LC & CL & CA & AC & O1 & O2 & CC & AA & DP & DL & DC & DA).
induction 1 as [p l Hp Hl Hpl | l c Hl Hc Hlc | c a Hc Ha Hca | x x' _ IH | x x' x'' _ IH1 _ IH2]; simpl.
- assert (E : rep p = rep (fst l)) by (destruct Hpl as [<- | <-]; [reflexivity | exact (line_rep P L C A o CS l (In_LIn _ _ Hl))]).
  rewrite E. destruct (Nat.eq_dec (rep (fst l)) r) as [_ | N]; [exact refl_a0' |].
  apply PLcon; [apply In_P3; rewrite E; tauto | apply In_L3; tauto | exact Hpl].
- assert (E : rep (fst l) = rep (cpt c)).
  { apply LIn_cases in Hlc; destruct Hlc as [X | X]; [exact (proj1 (dart_rep c l Hc X)) |].
    rewrite <- (line_rep P L C A o CS l (In_LIn _ _ Hl)). assert (Y := proj1 (dart_rep c _ Hc X)); destruct l; exact Y. }
  destruct (Nat.eq_dec (rep (fst l)) r) as [Er | N].
  + rewrite E in Er; apply (circ_r c Hc) in Er.
    destruct Er as [-> | ->]; [destruct (eq_listline_dec c0 c0) as [_ | X]; [exact refl_a0' | congruence] |].
    destruct (eq_listline_dec g c0) as [X | _]; [exact refl_a0' |]; destruct (eq_listline_dec g g) as [_ | X]; [exact refl_a0' | congruence].
  + assert (Nc : c <> c0 /\ c <> g) by (split; intro X; subst c; apply N; rewrite E; apply circ_r; [exact Hc0C | now left | exact HgC | now right]).
    destruct (eq_listline_dec c c0) as [X | _]; [tauto |]; destruct (eq_listline_dec c g) as [X | _]; [tauto |].
    apply LCcon; [apply In_L3; tauto | apply In_C3; tauto | exact Hlc].
- destruct (eq_listline_dec c c0) as [-> | N1].
  + rewrite (area_c0 a Ha Hca); destruct (eq_listcircuit_dec a0 a0) as [_ | X]; [exact refl_a0' | congruence].
  + destruct (eq_listline_dec c g) as [-> | N2].
    * rewrite (area_g a Ha Hca); destruct (eq_listcircuit_dec [g] a0) as [_ | _]; [exact refl_a0' |].
      destruct (eq_listcircuit_dec [g] [g]) as [_ | X]; [exact refl_a0' | congruence].
    * assert (Hc3 : In c C3) by (apply In_C3; tauto).
      destruct (eq_listcircuit_dec a a0) as [-> | Na].
      -- apply CAcon; [exact Hc3 | apply In_A3; now left | unfold a0'; apply in_in_remove; assumption].
      -- destruct (eq_listcircuit_dec a [g]) as [-> | Ng]; [exfalso; destruct Hca as [E | []]; congruence |].
         apply CAcon; [exact Hc3 | apply In_A3; right; tauto | exact Hca].
- apply SYMME, IH.
- exact (TRANS _ _ _ _ _ _ _ IH1 IH2).
Qed.

Theorem CN3 : PLCAconnected P3 L3 C3 A3.
Proof.
assert (Pre : forall v, OIn P3 L3 C3 A3 v -> exists x, OIn P L C A x /\ phi3 x = v).
{ intros [p | l | c | a] Hv; simpl in Hv.
  - apply In_P3 in Hv; exists (o_point p); split; [exact (proj1 Hv) | simpl; destruct (Nat.eq_dec (rep p) r); [tauto | reflexivity]].
  - apply In_L3 in Hv; exists (o_line l); split; [exact (proj1 Hv) | simpl; destruct (Nat.eq_dec (rep (fst l)) r); [tauto | reflexivity]].
  - apply In_C3 in Hv; destruct Hv as [Hc [N1 N2]].
    exists (o_circuit c); split; [exact Hc | simpl; destruct (eq_listline_dec c c0); [congruence |]; destruct (eq_listline_dec c g); [congruence | reflexivity]].
  - apply In_A3 in Hv; destruct Hv as [-> | [Ha [N1 N2]]].
    + exists (o_area a0); split; [exact Ha0 | simpl; destruct (eq_listcircuit_dec a0 a0); [reflexivity | congruence]].
    + exists (o_area a); split; [exact Ha | simpl; destruct (eq_listcircuit_dec a a0); [congruence |]; destruct (eq_listcircuit_dec a [g]); [congruence | reflexivity]]. }
intros v w Hv Hw; destruct (Pre v Hv) as [x [Hx <-]], (Pre w Hw) as [x' [Hx' <-]].
apply phi3_conn, CN; assumption.
Qed.

Theorem reduce_loop_condition : PLCAplanarity_condition P3 L3 C3 A3 o.
Proof. exact (conj CT3 (conj CS3 (conj VX3 (conj CN3 EU3)))). Qed.

End ReduceLoop.
