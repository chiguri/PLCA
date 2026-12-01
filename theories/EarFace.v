(** * 耳は両側の Circuit の中で連続している

    どの Circuit も、ある向きつき Line とその逆向きを両方含まない（[two_sided]）地図で、
    耳 F の途中の点に触れる Line が F のものだけなら、
    F の続く 2 本 a, b について、a を含む Circuit の中で a の直後は b、
    reverse b を含む Circuit の中で reverse b の直後は reverse a。
    したがって、ある Circuit は F ++ U、ある Circuit は (reverse_linelist F) ++ W の形に回せる。 *)

From Stdlib Require Import List Relations Lia Permutation Arith.
From PLCA Require Import EqIn Rotate PLCAobject PLCAvertex Graph MapEuler Split Ear Components EarDelete.
Import ListNotations.

Definition two_sided (C : list Circuit) : Prop := forall c d, In c C -> In d c -> ~ In (reverse d) c.

(** 長さ 2 以上の閉じた列では、どの要素にも直後がある *)
Lemma exists_next (c : list Line) (a : Line) : 2 <= length c -> In a c -> exists b, cyc_next c a b.
Proof.
intros Len H; destruct (in_split _ _ H) as [A [B E]]; subst c.
destruct B as [| b B].
- destruct A as [| h A]; [simpl in Len; lia |]. exists h; right; exists A; reflexivity.
- exists b; left; exists A, B; reflexivity.
Qed.

(** NoDup な列で、直前は一意 *)
Lemma adj_prev_unique (F : list Line) (a a' b : Line) : NoDup F -> adj F a b -> adj F a' b -> a = a'.
Proof.
intros N H1 H2; apply (cyc_prev_functional F a a' b N); apply cyc_next_adj; assumption.
Qed.

Lemma NoDup_of_map {X Y : Type} (f : X -> Y) (K : list X) : NoDup (map f K) -> NoDup K.
Proof.
induction K as [| a K IH]; intro N; simpl in N; [constructor |]; apply NoDup_cons_iff in N; destruct N as [Na N].
constructor; [intro H; apply Na, in_map, H | apply IH, N].
Qed.

Section Chain.

Variables (P : list Point) (L : list Line) (C : list Circuit).
Hypothesis M : MapOK P L C.
Hypothesis TS : two_sided C.

Variables (y z : Point) (F : list Line).
Hypothesis Wk : walk y F z.
Hypothesis NDF : NoDup (map fst F).
Local Notation I := (tl (map fst F)).
Hypothesis Nz : ~ In z I.
Hypothesis Iout : forall p, In p I -> forall l, In l L -> InPL p l -> LIn l F.
Hypothesis FL : forall d, In d F -> LIn d L.

Lemma NDF' : NoDup F.
Proof. exact (NoDup_of_map fst F NDF). Qed.

(** 続く a, b の間の点は途中の点 *)
Lemma adj_mid (a b : Line) : adj F a b -> snd a = fst b /\ In (fst b) I.
Proof.
intros [A [B E]]; rewrite E in Wk. destruct (walk_app_inv _ _ _ _ Wk) as [q [_ [_ [Eb _]]]].
split; [exact (eq_sym Eb) |]. rewrite E; destruct A as [| h A]; simpl; [now left |].
rewrite map_app; apply in_or_app; right; simpl; right; now left.
Qed.

(** 途中の点 v から出る向きつき Line で L にあるものは、F の中で v から出るものか、v に入るものの逆 *)
Lemma at_mid (a b d : Line) : adj F a b -> LIn d L -> fst d = fst b -> d = b \/ d = reverse a.
Proof.
intros Hab Hd Ed.
destruct (adj_mid a b Hab) as [Eab Hv].
assert (Hab' := Hab); destruct Hab' as [A [B EF]].
assert (Ia : In a F) by (rewrite EF; apply in_or_app; right; now left).
assert (Ib : In b F) by (rewrite EF; apply in_or_app; right; right; now left).
assert (HdF : LIn d F).
{ apply LIn_cases in Hd; destruct Hd as [Hd | Hd].
  - apply (Iout (fst b) Hv d Hd); left; exact Ed.
  - apply (LIn_eq_ul (reverse d)); [constructor 2; apply reverse_reverse' |].
    apply (Iout (fst b) Hv _ Hd); destruct d; unfold InPL, reverse; simpl in *; right; exact Ed. }
apply LIn_cases in HdF; destruct HdF as [HdF | HdF].
- left; exact (NoDup_map_inj_in fst F d b NDF HdF Ib Ed).
- right. (* reverse d は v に入る F の Line *)
  destruct (eq_dline_dec (reverse d) a) as [E | N]; [rewrite <- E, reverse_reverse'; reflexivity |].
  exfalso. destruct (in_split _ _ HdF) as [A' [B' EF']].
  destruct B' as [| f' B'].
  + (* reverse d が最後：snd = z が途中の点になる *)
    apply Nz. rewrite EF' in Wk. destruct (walk_app_inv _ _ _ _ Wk) as [q [_ [_ Ez]]]. simpl in Ez.
    rewrite <- Ez. destruct d; simpl in *; rewrite Ed; exact Hv.
  + assert (Hadj : adj F (reverse d) f') by (exists A', B'; exact EF').
    destruct (adj_mid _ _ Hadj) as [E2 _].
    assert (Ef : f' = b).
    { apply (NoDup_map_inj_in fst F f' b NDF); [rewrite EF'; apply in_or_app; right; right; now left | exact Ib |].
      rewrite <- E2; destruct d; simpl in *; congruence. }
    subst f'. apply N, (adj_prev_unique F _ _ b NDF' Hadj Hab).
Qed.

Lemma face_next (a b : Line) (c : Circuit) : adj F a b -> In c C -> In a c -> cyc_next c a b.
Proof.
intros Hab Hc Ha.
destruct (exists_next c a (mo_len _ _ _ M c Hc) Ha) as [d Hn].
assert (Ed : fst d = fst b) by (rewrite <- (mo_closed _ _ _ M c a d Hc Hn); exact (proj1 (adj_mid a b Hab))).
destruct (at_mid a b d Hab (mo_CL _ _ _ M c d Hc (proj2 (cyc_next_in _ _ _ Hn))) Ed) as [-> | ->]; [exact Hn |].
exfalso; exact (TS c a Hc Ha (proj2 (cyc_next_in _ _ _ Hn))).
Qed.

Lemma face_next_rev (a b : Line) (c : Circuit) : adj F a b -> In c C -> In (reverse b) c -> cyc_next c (reverse b) (reverse a).
Proof.
intros Hab Hc Hb.
destruct (exists_next c _ (mo_len _ _ _ M c Hc) Hb) as [d Hn].
assert (Ed : fst d = fst b) by (rewrite <- (mo_closed _ _ _ M c _ d Hc Hn); destruct b; reflexivity).
destruct (at_mid a b d Hab (mo_CL _ _ _ M c d Hc (proj2 (cyc_next_in _ _ _ Hn))) Ed) as [-> | ->]; [| exact Hn].
exfalso; apply (TS c (reverse b) Hc Hb); rewrite reverse_reverse'; exact (proj2 (cyc_next_in _ _ _ Hn)).
Qed.

End Chain.

(** 続く要素がすべて c の中でも続いていれば、c は F ++ U の形に回せる *)
Lemma chain_rot (c : list Line) (F : list Line) :
  NoDup c -> NoDup F -> F <> [] -> In (hd (0, 0) F) c ->
  (forall a b, adj F a b -> In a c -> cyc_next c a b) -> exists U, Rot c (F ++ U).
Proof.
intros Nc NF Fne Hh Hadj.
induction F as [| b F IH] using rev_ind; [congruence |].
destruct (list_case F) as [EF | [a0 [F' EF]]].
- subst F; simpl in *. destruct (in_split _ _ Hh) as [A [B E]].
  exists (B ++ A); rewrite E; apply split_rot.
- destruct IH as [U RU].
  + exact (nodup_app_l _ _ NF).
  + rewrite EF; discriminate.
  + rewrite EF in Hh |- *; simpl in *; exact Hh.
  + intros a b' H; apply Hadj; destruct H as [A [B E]]; exists A, (B ++ [b]); rewrite E, <- app_assoc; reflexivity.
  + destruct (@exists_last _ F ltac:(rewrite EF; discriminate)) as [F0 [a Ea]].
    assert (Hab : adj (F ++ [b]) a b) by (exists F0, []; rewrite Ea, <- app_assoc; reflexivity).
    assert (Ia : In a c) by (apply (RotIn_r a c (F ++ U)); [rewrite Ea; apply in_or_app; left; apply in_or_app; right; now left | exact RU]).
    assert (Hn := cyc_next_Rot _ _ _ _ RU (Hadj a b Hab Ia)).
    assert (NcU : NoDup (F ++ U)) by (apply (Permutation_NoDup (RotPerm _ _ RU)), Nc).
    destruct (list_case U) as [EU | [u [U' EU]]].
    * exfalso. rewrite EU, app_nil_r in Hn, NcU.
      destruct F0 as [| f0 F0'].
      { simpl in Ea; rewrite Ea in Hn. destruct Hn as [[l1 [l2 E]] | [l E]].
        - destruct l1 as [| x [| x' l1]]; simpl in E; discriminate.
        - destruct l; simpl in E; [discriminate | destruct l; discriminate]. }
      assert (Hw : cyc_next F a f0) by (rewrite Ea; right; exists F0'; reflexivity).
      assert (Eb := cyc_next_functional F a b f0 NcU Hn Hw); subst b.
      apply (nodup_app_disj F [f0] NF f0); [rewrite Ea; now left | now left].
    * assert (Eb : b = u).
      { apply (cyc_next_functional _ a _ _ NcU Hn). rewrite Ea, EU, <- app_assoc; apply cyc_next_adj; exists F0, U'; reflexivity. }
      subst u; exists U'; rewrite <- app_assoc; simpl; rewrite <- EU; exact RU.
Qed.

(** ** グラフの補題 *)

Lemma gconn_LIn_mono (S T : list Line) :
  (forall x, In x S -> In x T \/ In (reverse x) T) -> forall p q, gconn S p q -> gconn T p q.
Proof.
intros H p q G; induction G as [p | p q r He G IH]; [constructor |].
apply (g_step _ _ q); [| exact IH].
destruct He as [He | He]; destruct (H _ He) as [X | X]; [left | right | right | left]; destruct q; simpl in X; exact X.
Qed.

Lemma rem_ul_eq (a b : Line) (S : list Line) : eq_ul a b -> forall x, In x (rem_ul a S) -> In x (rem_ul b S).
Proof.
intros U x Hx; apply In_rem_ul in Hx; apply In_rem_ul; split; [tauto |].
intro X; apply (proj2 Hx), (eq_ul_trans _ _ _ X (eq_ul_sym _ _ U)).
Qed.

(** 連結で橋がなければ、どの Line を除いても連結 *)
Lemma conn_rem_ul (S : list Line) (d : Line) :
  bridgeless_on S -> forall p q, gconn S p q -> gconn (rem_ul d S) p q.
Proof.
intros Hb p q G; induction G as [p | p q r He G IH]; [constructor |].
apply (gconn_trans _ _ q); [| exact IH].
destruct He as [He | He].
- destruct (eq_uline_dec (p, q) d) as [U | N].
  + apply (gconn_incl (rem_ul (p, q) S)); [apply rem_ul_eq, U | exact (Hb (p, q) He)].
  + apply (g_step _ _ q); [left; apply In_rem_ul; split; assumption | constructor].
- destruct (eq_uline_dec (q, p) d) as [U | N].
  + apply gconn_sym, (gconn_incl (rem_ul (q, p) S)); [apply rem_ul_eq, U | exact (Hb (q, p) He)].
  + apply (g_step _ _ q); [right; apply In_rem_ul; split; assumption | constructor].
Qed.

(** 閉じた列で、d を除いた残りは snd d から fst d への walk *)
Lemma closed_rest_walk (c : list Line) (d : Line) (X : list Line) :
  (forall u v, cyc_next c u v -> snd u = fst v) -> Rot c (d :: X) -> X <> [] -> walk (snd d) X (fst d).
Proof.
intros Cl R NX.
assert (Cl' : forall u v, cyc_next (d :: X) u v -> snd u = fst v) by (intros u v H; apply Cl, (cyc_next_Rot _ _ _ _ (Rot_sym _ _ R)), H).
destruct X as [| x1 X1]; [congruence |].
assert (W := walk_adj x1 X1 ltac:(intros u v [a [b E]]; apply Cl'; apply cyc_next_adj; exists (d :: a), b; rewrite E; reflexivity)).
assert (E1 : snd d = fst x1) by (apply Cl'; apply cyc_next_adj; exists [], X1; reflexivity).
assert (E2 : snd (last (x1 :: X1) x1) = fst d).
{ destruct (@exists_last _ (x1 :: X1) ltac:(discriminate)) as [X' [t Et]].
  rewrite Et, last_last. apply Cl'. right; exists X'; rewrite Et; reflexivity. }
rewrite E1, <- E2; exact W.
Qed.

(** ** 最後の耳を地図に当てはめる *)

Section MapEar.

Variables (P : list Point) (L : list Line) (C : list Circuit).
Hypothesis M : MapOK P L C.
Hypothesis Sph : length P + length C = length L + 2.
Hypothesis TS : two_sided C.

Variables (H' : list Line) (y z : Point) (F : list Line).
Hypothesis E : ear H' L y z F.
Hypothesis Cov : forall l, In l L -> LIn l H' \/ LIn l F.
Hypothesis H'L : forall d, In d H' -> LIn d L.
Hypothesis Hc' : conn_on H'.
Hypothesis Hb' : bridgeless_on H'.

Local Notation I := (tl (map fst F)).
Local Notation rF := (reverse_linelist F).

Lemma Iout' : forall p, In p I -> forall l, In l L -> InPL p l -> LIn l F.
Proof.
intros p Hp l Hl Hpl; destruct (Cov l Hl) as [X | X]; [| exact X].
exfalso; exact (e_int _ _ _ _ _ E p Hp (LIn_touch H' l p X Hpl)).
Qed.

Lemma H'_notF (l : Line) : In l H' -> ~ LIn l F.
Proof.
intros Hl X; apply LIn_cases in X; destruct X as [X | X].
- exact (e_H _ _ _ _ _ E l X (In_LIn _ _ Hl)).
- apply (e_H _ _ _ _ _ E _ X), In_LIn_rev; rewrite reverse_reverse'; exact Hl.
Qed.

Lemma F_pts (f : Line) : In f F -> (fst f = y \/ In (fst f) I) /\ (snd f = z \/ In (snd f) I).
Proof.
intro Hf; assert (W := e_walk _ _ _ _ _ E); destruct (in_split _ _ Hf) as [A [B EF]].
split.
- destruct A as [| a A]; simpl in EF; subst F.
  + left; exact (proj1 W).
  + right; simpl; rewrite map_app; apply in_or_app; right; now left.
- rewrite EF in W; destruct (walk_app_inv _ _ _ _ W) as [q [_ [_ W2]]].
  destruct B as [| b B]; [left; exact W2 |].
  right; destruct W2 as [Eb _]; rewrite <- Eb, EF.
  destruct A as [| a A]; simpl; [now left |]. rewrite map_app; apply in_or_app; right; simpl; right; now left.
Qed.

Lemma pts_touch (p : Point) : In p P -> ~ In p I -> touch H' p.
Proof.
intros Hp NI; destruct (mo_PL _ _ _ M p Hp) as [l [Hl Hpl]].
destruct (Cov l Hl) as [X | X]; [exact (LIn_touch H' l p X Hpl) |].
apply LIn_cases in X.
assert (Ends : exists f, In f F /\ (p = fst f \/ p = snd f)).
{ destruct X as [X | X]; [exists l; split; [exact X | destruct Hpl; [left | right]; congruence] |].
  exists (reverse l); split; [exact X | destruct l; unfold InPL, reverse in *; simpl in *; destruct Hpl; [right | left]; congruence]. }
destruct Ends as [f [Hf [-> | ->]]]; destruct (F_pts f Hf) as [[Y | Y] [Z | Z]]; try contradiction.
- rewrite Y; exact (e_y _ _ _ _ _ E).
- rewrite Y; exact (e_y _ _ _ _ _ E).
- rewrite Z; exact (e_zH _ _ _ _ _ E).
- rewrite Z; exact (e_zH _ _ _ _ _ E).
Qed.

Lemma H'_to_L' (x : Line) : In x H' -> In x (L' L F) \/ In (reverse x) (L' L F).
Proof.
intro Hx; assert (HL := H'L x Hx); assert (NF := H'_notF x Hx).
apply LIn_cases in HL; destruct HL as [HL | HL]; [left | right]; apply In_L'; split; auto.
intro X; apply NF; rewrite <- (reverse_reverse' x); apply LIn_reverse, X.
Qed.

Lemma Conn' : gconnected (P' P F) (L' L F).
Proof.
intros p q Hp Hq; apply In_P' in Hp, Hq.
apply (gconn_LIn_mono H'); [exact H'_to_L' |].
apply Hc'; apply pts_touch; tauto.
Qed.

Lemma Wk : walk y F z.
Proof. exact (e_walk _ _ _ _ _ E). Qed.
Lemma NDF : NoDup (map fst F).
Proof. exact (e_nd _ _ _ _ _ E). Qed.
Lemma Nz : ~ In z I.
Proof. exact (e_z _ _ _ _ _ E). Qed.
Lemma FL : forall d, In d F -> LIn d L.
Proof. exact (e_G _ _ _ _ _ E). Qed.

Lemma NDrF : NoDup rF.
Proof.
unfold reverse_linelist; apply NoDup_rev, NoDup_map_inj; [| exact (NDF' F NDF)].
intros a b Eab; rewrite <- (reverse_reverse' a), Eab; apply reverse_reverse'.
Qed.

Lemma adj_rF (a b : Line) : adj rF a b -> adj F (reverse b) (reverse a).
Proof.
intro H; apply reverse_linelist_adj in H; rewrite reverse_linelist_involutive in H; exact H.
Qed.

Theorem map_ear : exists U W n1 n2,
  In n1 C /\ In n2 C /\ n1 <> n2 /\ Rot n1 (F ++ U) /\ Rot n2 (rF ++ W) /\ U ++ W <> [] /\
  (forall d, In d U -> ~ In (reverse d) W) /\
  MapOK (P' P F) (L' L F) (C' C U W n1 n2) /\
  length (P' P F) + length (C' C U W n1 n2) = length (L' L F) + 2.
Proof.
assert (Fne := e_ne _ _ _ _ _ E).
destruct (list_case F) as [EF | [f1 [F1 EF1]]]; [contradiction |].
destruct (@exists_last _ F Fne) as [F2 [fm EF2]].
assert (Ey : fst f1 = y) by (assert (W := Wk); rewrite EF1 in W; exact (proj1 W)).
assert (Ez : snd fm = z) by (assert (W := Wk); rewrite EF2 in W; destruct (walk_app_inv _ _ _ _ W) as [q [_ [_ X]]]; exact X).
(* n1：f1 を含む Circuit *)
destruct (mo_dart _ _ _ M f1 (FL f1 ltac:(rewrite EF1; now left))) as [n1 [Hn1 I1]].
destruct (chain_rot n1 F (mo_nodupc _ _ _ M n1 Hn1) (NDF' F NDF) Fne ltac:(rewrite EF1; exact I1)
  (fun a b H Ha => face_next P L C M TS y z F Wk NDF Nz Iout' a b n1 H Hn1 Ha)) as [U R1].
(* n2：reverse fm を含む Circuit *)
assert (HrF : rF = reverse fm :: reverse_linelist F2) by (rewrite EF2, reverse_linelist_snoc; reflexivity).
destruct (mo_dart _ _ _ M (reverse fm) (LIn_reverse _ _ (FL fm ltac:(rewrite EF2; apply in_or_app; right; now left)))) as [n2 [Hn2 I2]].
destruct (chain_rot n2 rF (mo_nodupc _ _ _ M n2 Hn2) NDrF ltac:(rewrite HrF; discriminate) ltac:(rewrite HrF; exact I2)) as [W R2].
{ intros a b H Ha. assert (X := face_next_rev P L C M TS y z F Wk NDF Nz Iout' (reverse b) (reverse a) n2 (adj_rF a b H) Hn2).
  rewrite !reverse_reverse' in X; exact (X Ha). }
assert (rf1_n2 : In (reverse f1) n2).
{ assert (X : In (reverse f1) rF) by (apply in_rll; rewrite reverse_reverse', EF1; now left).
  exact (RotIn_r _ _ _ (in_or_app _ _ _ (or_introl X)) R2). }
assert (Ne : n1 <> n2) by (intro X; subst n2; exact (TS n1 f1 Hn1 I1 rf1_n2)).
assert (UD := ear_ul_distinct y z F Wk NDF Nz (e_loop _ _ _ _ _ E)).
(* U ++ W は空でない *)
assert (UWne : U ++ W <> []).
{ intro X; apply app_eq_nil in X; destruct X as [EU EW]; subst U W.
  rewrite app_nil_r in R1, R2.
  assert (L2 : 2 <= length F) by (rewrite <- (Permutation_length (RotPerm _ _ R1)); exact (mo_len _ _ _ M n1 Hn1)).
  destruct F2 as [| f1' F3].
  { rewrite EF2 in L2; simpl in L2; lia. }
  assert (Ef1 : f1' = f1) by (rewrite EF1 in EF2; injection EF2; auto). subst f1'.
  assert (ND1 : NoDup F) by exact (NDF' F NDF).
  assert (W1 : cyc_next F fm f1) by (rewrite EF2; right; exists F3; reflexivity).
  assert (W2 : cyc_next rF (reverse f1) (reverse fm))
    by (rewrite EF2, reverse_linelist_snoc, reverse_linelist_cons; right; exists (reverse_linelist F3); reflexivity).
  assert (Orb : forall d d', next_around C d d' -> (d = f1 \/ d = reverse fm) -> (d' = f1 \/ d' = reverse fm)).
  { intros d d' [c [Hc Hn]] [-> | ->].
    - right. assert (Ec : c = n2) by exact (mo_uniq _ _ _ M c n2 _ Hc Hn2 (proj1 (cyc_next_in _ _ _ Hn)) rf1_n2). subst c.
      exact (cyc_next_functional rF _ _ _ NDrF (cyc_next_Rot _ _ _ _ R2 Hn) W2).
    - left. rewrite reverse_reverse' in Hn.
      assert (Ec : c = n1) by (apply (mo_uniq _ _ _ M c n1 fm Hc Hn1 (proj1 (cyc_next_in _ _ _ Hn))); assert (X : In fm F) by (rewrite EF2; apply in_or_app; right; now left); exact (RotIn_r fm n1 F X R1)). subst c.
      exact (cyc_next_functional F _ _ _ ND1 (cyc_next_Rot _ _ _ _ R1 Hn) W1). }
  destruct (e_y _ _ _ _ _ E) as [l [Hl Hyl]].
  set (dy := if Nat.eq_dec (fst l) y then l else reverse l).
  assert (Edy : fst dy = y) by (unfold dy; destruct (Nat.eq_dec (fst l) y); [assumption | destruct Hyl; [contradiction | destruct l; simpl in *; assumption]]).
  assert (LdyL : LIn dy L) by (unfold dy; destruct (Nat.eq_dec (fst l) y); [| apply LIn_reverse]; exact (H'L l Hl)).
  assert (NdyF : ~ LIn dy F).
  { unfold dy; destruct (Nat.eq_dec (fst l) y); [exact (H'_notF l Hl) |].
    intro X; apply (H'_notF l Hl); rewrite <- (reverse_reverse' l); apply LIn_reverse, X. }
  assert (Hy : In y P).
  { rewrite <- Ey; destruct (LIn_cases _ _ (FL f1 ltac:(rewrite EF1; now left))) as [X | X];
      [apply (mo_LP _ _ _ M _ f1 X); left; reflexivity | apply (mo_LP _ _ _ M _ _ X); destruct f1; right; reflexivity]. }
  assert (R := mo_vertex _ _ _ M y f1 dy Hy (conj Ey (FL f1 ltac:(rewrite EF1; now left))) (conj Edy LdyL)).
  apply clos_rt_rt1n in R.
  assert (Gen : forall a b, clos_refl_trans_1n Line (next_around C) a b -> (a = f1 \/ a = reverse fm) -> (b = f1 \/ b = reverse fm)).
  { intros a b R'; induction R' as [| a c b S R' IH]; [tauto | intro Ha; apply IH, (Orb a c S Ha)]. }
  destruct (Gen _ _ R (or_introl eq_refl)) as [X | X]; apply NdyF; rewrite X.
  - apply In_LIn; rewrite EF1; now left.
  - apply In_LIn_rev; rewrite reverse_reverse', EF2; apply in_or_app; right; now left. }
assert (Mk := ear_delete_ok P L C F U W n1 n2 y z (pre_of_map _ _ _ M) Hn1 Hn2 Ne R1 R2 Wk Fne NDF Iout' Nz UWne Conn' f1 fm F1 F2 EF1 EF2 Ey Ez).
assert (Sk := ear_delete_sphere P L C F U W n1 n2 y z (pre_of_map _ _ _ M) Hn1 Hn2 Ne R1 NDF f1 fm F1 EF1 Ey Ez UD Sph).
exists U, W, n1, n2; do 6 (split; [assumption |]); split; [| split; assumption].
(* n1 と n2 は F 以外を共有しない *)
intros d Hd Hd'.
apply (same_face_bridge _ _ _ (U ++ W) d Mk Sk (m_L' P L C F U W n1 n2 (pre_of_map _ _ _ M) Hn1 Hn2 Ne R1 R2 d ltac:(apply in_or_app; now left))
  ltac:(left; reflexivity) ltac:(apply in_or_app; now left) ltac:(apply in_or_app; now right)).
intros p q Hp Hq; apply In_P' in Hp, Hq.
apply (gconn_LIn_mono (rem_ul d H')).
- intros x Hx; apply In_rem_ul in Hx; destruct Hx as [Hx Nx].
  assert (N1 : x <> d) by (intro X; apply Nx; rewrite X; constructor).
  assert (N2 : x <> reverse d) by (intro X; apply Nx; rewrite X; constructor 2; apply reverse_reverse').
  assert (N3 : reverse x <> d) by (intro X; apply N2; rewrite <- X, reverse_reverse'; reflexivity).
  assert (N4 : reverse x <> reverse d) by (intro X; apply N1; rewrite <- (reverse_reverse' x), X; apply reverse_reverse').
  destruct (H'_to_L' x Hx) as [X | X]; [left | right]; apply in_in_remove; auto; apply in_in_remove; auto.
- apply conn_rem_ul; [exact Hb' |]. apply Hc'; apply pts_touch; tauto.
Qed.

End MapEar.

(** ** まとめ：球面の地図と面 h について、h の Line だけでなければ、h に触れない耳がある *)

Lemma LIn_mono (d : Line) (S T : list Line) : (forall x, In x S -> In x T) -> LIn d S -> LIn d T.
Proof. intros H X; apply LIn_cases in X; destruct X as [X | X]; [apply In_LIn | apply In_LIn_rev]; apply H, X. Qed.

Section Whole.

Variables (P : list Point) (L : list Line) (C : list Circuit).
Hypothesis M : MapOK P L C.
Hypothesis Sph : length P + length C = length L + 2.
Hypothesis TS : two_sided C.

Lemma L_conn : conn_on L.
Proof.
intros p q [l [Hl Hp]] [l' [Hl' Hq]].
apply (mo_conn _ _ _ M); [exact (mo_LP _ _ _ M p l Hl Hp) | exact (mo_LP _ _ _ M q l' Hl' Hq)].
Qed.

Lemma L_bl : bridgeless_on L.
Proof.
intros l Hl.
destruct (mo_dart _ _ _ M l (In_LIn _ _ Hl)) as [c1 [Hc1 I1]].
destruct (mo_dart _ _ _ M (reverse l) (LIn_reverse _ _ (In_LIn _ _ Hl))) as [c2 [Hc2 I2]].
assert (Ne : c1 <> c2) by (intro X; subst c2; exact (TS c1 l Hc1 I1 I2)).
destruct (in_split _ _ I1) as [A1 [B1 E1]], (in_split _ _ I2) as [A2 [B2 E2]].
assert (M' := MapEuler.delete_ok P L C c1 c2 l A1 B1 A2 B2 M Hl Hc1 Hc2 Ne E1 E2).
assert (G := mo_conn _ _ _ M' (fst l) (snd l) (mo_LP _ _ _ M _ l Hl (or_introl eq_refl)) (mo_LP _ _ _ M _ l Hl (or_intror eq_refl))).
apply (gconn_incl (MapEuler.L' L l)); [| exact G].
intros x Hx; unfold MapEuler.L' in Hx; apply in_remove in Hx; destruct Hx as [Hx N].
apply In_rem_ul; split; [exact Hx |]; intro U; apply eq_ul_cases in U; destruct U as [U | U]; [congruence |].
subst l. assert (X := mo_ulL _ _ _ M _ _ Hx Hl (reverse_ul _ _ eq_refl)).
apply (mo_noloop _ _ _ M x Hx). rewrite X at 2. reflexivity.
Qed.

Lemma noloop_L : forall l, In l L -> fst l <> snd l.
Proof. exact (mo_noloop _ _ _ M). Qed.

Variable h : Circuit.
Hypothesis Hh : In h C.

Lemma h_L : forall d, In d h -> LIn d L.
Proof. intros d Hd; exact (mo_CL _ _ _ M h d Hh Hd). Qed.

Lemma h_rest (l : Line) : In l h -> exists X, Rot h (l :: X) /\ X <> [] /\ walk (snd l) X (fst l).
Proof.
intro Hl; destruct (in_split _ _ Hl) as [A [B E]].
assert (R : Rot h (l :: B ++ A)) by (rewrite E; apply split_rot).
assert (NX : B ++ A <> []).
{ intro X; assert (Le := mo_len _ _ _ M h Hh); rewrite (Permutation_length (RotPerm _ _ R)), X in Le; simpl in Le; lia. }
exists (B ++ A); split; [exact R | split; [exact NX |]].
apply (closed_rest_walk h); [intros u v H; exact (mo_closed _ _ _ M h u v Hh H) | exact R | exact NX].
Qed.

Lemma h_conn : conn_on h.
Proof.
assert (Hall : forall d, In d h -> forall d0, In d0 h -> gconn h (fst d0) (fst d) /\ gconn h (fst d0) (snd d)).
{ intros d Hd d0 Hd0. destruct (h_rest d0 Hd0) as [X [R [NX W]]].
  assert (W' : walk (fst d0) (d0 :: X) (fst d0)) by (split; [reflexivity | exact W]).
  apply (walk_points h (fst d0) (fst d0) (d0 :: X) W'); [intros x Hx; apply In_LIn, (RotIn_r x h _ Hx R) |].
  exact (RotIn d h _ Hd R). }
intros p q [l [Hl Hp]] [l' [Hl' Hq]].
destruct (Hall l Hl l Hl) as [A1 A2], (Hall l' Hl' l Hl) as [B1 B2].
apply (gconn_trans _ _ (fst l)); [| destruct Hq as [<- | <-]; assumption].
apply gconn_sym; destruct Hp as [<- | <-]; assumption.
Qed.

Lemma h_bl : bridgeless_on h.
Proof.
intros l Hl; destruct (h_rest l Hl) as [X [R [NX W]]].
apply gconn_sym, (walk_gconn' _ (snd l) (fst l) X W).
intros x Hx; apply In_LIn, In_rem_ul; split; [exact (RotIn_r x h (l :: X) (or_intror Hx) R) |].
assert (ND := Permutation_NoDup (RotPerm _ _ R) (mo_nodupc _ _ _ M h Hh)); apply NoDup_cons_iff in ND.
intro U; apply eq_ul_cases in U; destruct U as [U | U]; [subst x; exact (proj1 ND Hx) |].
apply (TS h l Hh Hl); rewrite U, reverse_reverse'; exact (RotIn_r x h (l :: X) (or_intror Hx) R).
Qed.

Theorem ear_of_map : (exists l, In l L /\ ~ LIn l h) ->
  exists y z F U W n1 n2,
    walk y F z /\ F <> [] /\ NoDup (map fst F) /\ ~ In z (tl (map fst F)) /\ (y = z -> 3 <= length F) /\
    (forall p, In p (tl (map fst F)) -> forall l, In l L -> InPL p l -> LIn l F) /\
    (forall d, In d F -> LIn d L /\ ~ LIn d h) /\
    In n1 C /\ In n2 C /\ n1 <> n2 /\ Rot n1 (F ++ U) /\ Rot n2 (reverse_linelist F ++ W) /\ U ++ W <> [] /\
    (forall d, In d U -> ~ In (reverse d) W) /\
    MapOK (P' P F) (L' L F) (C' C U W n1 n2) /\
    length (P' P F) + length (C' C U W n1 n2) = length (L' L F) + 2.
Proof.
intro Ex.
assert (hne : h <> []) by (intro X; assert (Le := mo_len _ _ _ M h Hh); rewrite X in Le; simpl in Le; lia).
destruct (last_ear L L_conn L_bl noloop_L h h_L hne h_conn h_bl Ex) as [H' [y [z [F [Sub [H'L [Hc' [Hb' [E Cov]]]]]]]]].
destruct (map_ear P L C M Sph TS H' y z F E Cov H'L Hc' Hb') as [U [W [n1 [n2 R]]]].
exists y, z, F, U, W, n1, n2.
split; [exact (e_walk _ _ _ _ _ E) |]. split; [exact (e_ne _ _ _ _ _ E) |].
split; [exact (e_nd _ _ _ _ _ E) |]. split; [exact (e_z _ _ _ _ _ E) |].
split; [exact (e_loop _ _ _ _ _ E) |].
split; [exact (Iout' L H' y z F E Cov) |].
split; [| exact R].
intros d Hd; split; [exact (e_G _ _ _ _ _ E d Hd) |].
intro X; exact (e_H _ _ _ _ _ E d Hd (LIn_mono d h H' Sub X)).
Qed.

End Whole.
