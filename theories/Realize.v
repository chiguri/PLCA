(** * B のまとめ：平面性の条件を満たす PLCA 式は I で作れる（組合せ的な実現可能性）

    PLCAplanarity_condition X ならば、I で作れる Y があって Y ≈' X（PLCAeq2）。
    |L| についての強い帰納法で示す。段階 3（stage3）で外せる部分を選び、
    - 耳なら reduce_condition で外し、帰納法の仮定で作り、readd_* で足し戻す。
    - 二つの面だけの閉路なら、outermost のときは base_loop、そうでなければ reduce_loop_condition と readd_loop。 *)

From Stdlib Require Import List Lia Permutation Arith Wf_nat.
From PLCA Require Import EqIn Rotate SetRemove PLCAobject PLCAtrail PLCApath PLCAconstraints PLCAconsistency.
From PLCA Require Import PLCAvertex PLCAplanar Graph MapEuler Split Ear Components EarDelete EarFace Removable.
From PLCA Require Import Deepest Stage3 Stage4 Reduce ReduceLoop PLCAeq2 ReAddBase ReAdd ReAddLoop.
From PLCA Require Import InductivePLCA IPLCAconsistency.
Import ListNotations.

(** ** 一般の補題 *)

Lemma simplepath_fst (a b : Point) (pl : list Point) (ll : list Line) :
  simplepath a b pl ll -> pl = map fst ll ++ [b].
Proof. induction 1; simpl; [reflexivity | rewrite IHsimplepath; reflexivity]. Qed.

Lemma o_nodup (o : Circuit) : oconstraint o -> NoDup (map fst o).
Proof.
intros [x [y [pl [ll [-> [S _]]]]]].
destruct (simplepath_lines_of _ _ _ _ S) as [_ [Nd _]].
rewrite (simplepath_fst _ _ _ _ S) in Nd.
simpl. apply (Permutation_NoDup (Permutation_sym (Permutation_cons_append _ _))); exact Nd.
Qed.

Lemma rot_nodup_fst (c c' : list Line) : Rot c c' -> NoDup (map fst c) -> NoDup (map fst c').
Proof. intros R N; exact (Permutation_NoDup (Permutation_map fst (RotPerm _ _ R)) N). Qed.

Lemma filter_lt {X : Type} (f : X -> bool) (l : list X) (x : X) :
  In x l -> f x = false -> length (filter f l) < length l.
Proof.
induction l as [| a l IH]; intros H Fx; [destruct H |].
simpl; destruct H as [-> | H].
- rewrite Fx; pose proof (filter_length_le f l); lia.
- destruct (f a); simpl; [specialize (IH H Fx); lia | pose proof (filter_length_le f l); lia].
Qed.

Lemma remove_comm {X : Type} (dec : forall x y : X, {x = y} + {x <> y}) (a b : X) (l : list X) :
  remove dec a (remove dec b l) = remove dec b (remove dec a l).
Proof.
induction l as [| c l IH]; simpl; [reflexivity |].
destruct (dec b c) as [Eb | Nb]; destruct (dec a c) as [Ea | Na]; simpl.
- exact IH.
- destruct (dec b c); [exact IH | contradiction].
- destruct (dec a c); [exact IH | contradiction].
- destruct (dec a c); [contradiction |]; destruct (dec b c); [contradiction |]; rewrite IH; reflexivity.
Qed.

Lemma In_rll (d : Line) (K : list Line) : In d (reverse_linelist K) <-> In (reverse d) K.
Proof.
unfold reverse_linelist; rewrite <- in_rev, in_map_iff; split.
- intros [x [<- Hx]]; rewrite reverse_reverse; exact Hx.
- intro H; exists (reverse d); rewrite reverse_reverse; split; [reflexivity | exact H].
Qed.

Lemma map_fst_rll_gen (K : list Line) : map fst (reverse_linelist K) = rev (map snd K).
Proof.
unfold reverse_linelist; rewrite map_rev, map_map; f_equal; apply map_ext; intros [p q]; reflexivity.
Qed.

(** ** |L| が減ること *)

Lemma L2_lt (L F : list Line) : (forall d, In d F -> LIn d L) -> F <> [] -> length (L2 L F) < length L.
Proof.
intros HL NF; destruct F as [| d F']; [contradiction |].
assert (Hd := HL d (or_introl eq_refl)); apply LIn_iff' in Hd.
unfold L2, L'.
destruct Hd as [Hd | Hd]; [apply (filter_lt _ _ d Hd) | apply (filter_lt _ _ (reverse d) Hd)];
  destruct (LIn_dec _ _) as [_ | N]; try reflexivity; exfalso; apply N.
- apply LIn_iff'; left; now left.
- apply LIn_iff'; right; rewrite reverse_reverse; now left.
Qed.

Section Decrease.

Variables (P : list Point) (L : list Line) (C : list Circuit) (A : list Area) (o : Circuit).
Hypothesis CT : PLCAconstraints L C A o.
Hypothesis CS : PLCAconsistency P L C A o.

Lemma L3_lt (r : Point) (g : Circuit) : In g (Cr P L C r) -> length (L3 P L r) < length L.
Proof.
intro Hg; apply In_Cr in Hg; destruct Hg as [Hg Er].
destruct (circ_trail L C A o CT g Hg) as [_ [_ [_ Len]]].
destruct g as [| d g']; [simpl in Len; lia |].
assert (Hd := circ_lines P L C A o CS _ Hg d (or_introl eq_refl)).
assert (Ed : rep P L (snd d) = rep P L (fst d)) by exact (line_rep P L C A o CS d Hd).
unfold cpt in Er; cbn [hd] in Er.
apply LIn_iff' in Hd; unfold L3.
destruct Hd as [Hd | Hd]; [apply (filter_lt _ _ d Hd) | apply (filter_lt _ _ (reverse d) Hd)].
- apply Bool.negb_false_iff, Nat.eqb_eq; exact Er.
- apply Bool.negb_false_iff, Nat.eqb_eq; destruct d as [p q]; simpl in *; rewrite <- Er; exact Ed.
Qed.

Lemma ear_L_lt (r y z : Point) (F U W : list Line) (n1 n2 : Circuit) :
  ear_data (Pr P L r) (Lr P L r) (Cr P L C r) y z F U W n1 n2 -> length (L2 L F) < length L.
Proof.
intro D; apply L2_lt; [| exact (ed_ne _ _ _ _ _ _ _ _ _ _ D)].
intros d Hd; exact (proj1 (proj1 (LIn_Lr P L C A o CS r d) (ed_L _ _ _ _ _ _ _ _ _ _ D d Hd))).
Qed.

End Decrease.

(** ** 耳の向きを入れ替える（U = [] のとき） *)

Section EarRev.

Variables (P : list Point) (L : list Line) (C : list Circuit).
Variables (y z : Point) (F W : list Line) (n1 n2 : Circuit).
Hypothesis D : ear_data P L C y z F [] W n1 n2.

Let T := tl (map fst F).

Lemma er_fst : map fst F = y :: T.
Proof.
destruct F as [| d F'] eqn:EF; [exfalso; exact (ed_ne _ _ _ _ _ _ _ _ _ _ D eq_refl) |].
assert (Wk := ed_walk _ _ _ _ _ _ _ _ _ _ D); simpl in Wk |- *; rewrite (proj1 Wk); reflexivity.
Qed.

Lemma er_rfst : map fst (reverse_linelist F) = z :: rev T.
Proof.
assert (E := walk_snd _ _ _ (ed_walk _ _ _ _ _ _ _ _ _ _ D)).
rewrite er_fst in E; simpl in E; injection E as E.
rewrite map_fst_rll_gen, <- E, rev_app_distr; reflexivity.
Qed.

Lemma er_tl : tl (map fst (reverse_linelist F)) = rev T.
Proof. rewrite er_rfst; reflexivity. Qed.

Lemma er_LIn (l : Line) : LIn l (reverse_linelist F) <-> LIn l F.
Proof. split; [apply LIn_reverse_linelist_inv | apply LIn_reverse_linelist]. Qed.

Lemma er_P' : P' P (reverse_linelist F) = P' P F.
Proof.
unfold P'; apply filter_ext; intro p; rewrite er_tl; fold T.
destruct (in_dec Nat.eq_dec p (rev T)) as [H | H]; destruct (in_dec Nat.eq_dec p T) as [H' | H'];
  try reflexivity; exfalso; [apply H'; apply in_rev, H | apply H; rewrite <- in_rev; exact H'].
Qed.

Lemma er_L' : L' L (reverse_linelist F) = L' L F.
Proof.
unfold L'; apply filter_ext; intro l.
destruct (LIn_dec l (reverse_linelist F)) as [H | H]; destruct (LIn_dec l F) as [H' | H'];
  try reflexivity; exfalso; [apply H', er_LIn, H | apply H, er_LIn, H'].
Qed.

Lemma er_C' : C' C W [] n2 n1 = C' C [] W n1 n2.
Proof. unfold C'; rewrite app_nil_r, remove_comm; reflexivity. Qed.

Lemma ear_rev : ear_data P L C z y (reverse_linelist F) W [] n2 n1.
Proof.
assert (Nd := ed_nd _ _ _ _ _ _ _ _ _ _ D); rewrite er_fst in Nd.
apply NoDup_cons_iff in Nd; destruct Nd as [NyT NdT].
assert (Nz := ed_z _ _ _ _ _ _ _ _ _ _ D); fold T in Nz.
constructor.
- exact (walk_rev _ _ _ (ed_walk _ _ _ _ _ _ _ _ _ _ D)).
- intro E; apply (ed_ne _ _ _ _ _ _ _ _ _ _ D).
  rewrite <- (reverse_linelist_involutive F), E; reflexivity.
- rewrite er_rfst; constructor; [rewrite <- in_rev; exact Nz | apply NoDup_rev, NdT].
- rewrite er_tl, <- in_rev; exact NyT.
- intro E; unfold reverse_linelist; rewrite length_rev, length_map.
  exact (ed_loop _ _ _ _ _ _ _ _ _ _ D (eq_sym E)).
- intros p Hp l Hl Hpl; rewrite er_tl, <- in_rev in Hp.
  apply er_LIn; exact (ed_out _ _ _ _ _ _ _ _ _ _ D p Hp l Hl Hpl).
- intros d Hd; apply In_rll in Hd; apply LIn_reverse_inv; exact (ed_L _ _ _ _ _ _ _ _ _ _ D _ Hd).
- exact (ed_n2 _ _ _ _ _ _ _ _ _ _ D).
- exact (ed_n1 _ _ _ _ _ _ _ _ _ _ D).
- intro E; exact (ed_ne12 _ _ _ _ _ _ _ _ _ _ D (eq_sym E)).
- exact (ed_R2 _ _ _ _ _ _ _ _ _ _ D).
- rewrite reverse_linelist_involutive; exact (ed_R1 _ _ _ _ _ _ _ _ _ _ D).
- rewrite app_nil_r; exact (ed_UW _ _ _ _ _ _ _ _ _ _ D).
- intros d _ [].
- rewrite er_P', er_L', er_C'; exact (ed_map _ _ _ _ _ _ _ _ _ _ D).
- rewrite er_P', er_L', er_C'; exact (ed_sph _ _ _ _ _ _ _ _ _ _ D).
Qed.

End EarRev.

(** ** 形の場合分け *)

Lemma rot_shape (m' U W : list Line) : Rot m' (U ++ W) ->
  (exists U1 U2, U = U1 ++ U2 /\ m' = U2 ++ W ++ U1) \/
  (exists W1 W2, W = W1 ++ W2 /\ m' = W2 ++ U ++ W1).
Proof.
intro R; destruct (Rot_divide _ _ _ (Rot_sym _ _ R)) as [[l3 [l4 [E1 E2]]] | [l3 [l4 [E1 E2]]]].
- right; exists l3, l4; split; assumption.
- left; exists l3, l4; split; assumption.
Qed.

Lemma F_shape (y z : Point) (F : list Line) : walk y F z -> F <> [] ->
  F = [(y, z)] \/ exists s e al, F = (y, s) :: al ++ [(e, z)].
Proof.
intros Wk NF; destruct F as [| d F']; [contradiction |].
simpl in Wk; destruct Wk as [Ed Wk]; destruct d as [p s]; simpl in *; subst p.
destruct F' as [| d' F''] eqn:EF.
- left; simpl in Wk; subst s; reflexivity.
- rewrite <- EF in Wk |- *.
  destruct (@exists_last _ F' ltac:(rewrite EF; discriminate)) as [al [t Et]].
  rewrite Et in Wk |- *; assert (Ez := walk_last _ _ _ _ Wk).
  right; exists s, (fst t), al; destruct t as [e z']; simpl in *; subst z'; reflexivity.
Qed.

Definition realizable (P : list Point) (L : list Line) (C : list Circuit) (A : list Area) (o : Circuit) : Prop :=
  exists P0 L0 C0 A0 o0, I P0 L0 C0 A0 o0 /\ PLCAeq2 P0 L0 C0 A0 o0 P L C A o.

(** ** 帰納法の一段 *)

Section Step.

Variables (P : list Point) (L : list Line) (C : list Circuit) (A : list Area) (o : Circuit).
Hypothesis CT : PLCAconstraints L C A o.
Hypothesis CS : PLCAconsistency P L C A o.
Hypothesis VX : PLCAvertex P L C.
Hypothesis CN : PLCAconnected P L C A.
Hypothesis EU : PLCAeuler P L C A.
Hypothesis IH : forall P' L' C' A' o', length L' < length L ->
  PLCAplanarity_condition P' L' C' A' o' -> realizable P' L' C' A' o'.

(** 耳を外して作り、足し戻す。W = [] か a1 = [n1] のときに向きを選べる *)
Lemma ear_step (r y z : Point) (F U W : list Line) (n1 n2 : Circuit) (a1 : Area) :
  ear_data (Pr P L r) (Lr P L r) (Cr P L C r) y z F U W n1 n2 ->
  In [n2] A -> In a1 A -> In n1 a1 -> W = [] \/ a1 = [n1] -> realizable P L C A o.
Proof.
intros D S2 Ha1 I1 Hcase.
assert (Cond := reduce_condition P L C A o CT CS VX CN EU r y z F U W n1 n2 a1 D S2 Ha1 I1).
destruct (IH _ _ _ _ _ (ear_L_lt P L C A o CS r y z F U W n1 n2 D) Cond)
  as [P' [L' [C' [A' [o' [IY HE]]]]]].
assert (CSY := proj1 (IPLCA_is_satisfied_with_consistency_and_constraints _ _ _ _ _ IY)).
destruct (extract P L C A o CT CS VX r y z F U W n1 n2 a1 D P' L' C' A' o' HE CSY)
  as [a' [m' [Ha' [Hm' [Rm' [LR1 [LR2 LR3]]]]]]].
assert (UW := ed_UW _ _ _ _ _ _ _ _ _ _ D).
destruct (F_shape y z F (ed_walk _ _ _ _ _ _ _ _ _ _ D) (ed_ne _ _ _ _ _ _ _ _ _ _ D)) as [EF | [s [e [al EF]]]];
destruct (rot_shape m' U W Rm') as [[U1 [U2 [EU' Em]]] | [W1 [W2 [EW Em]]]].
- destruct (list_case U) as [E0 | [u [U' E0]]].
  + destruct Hcase as [EW | Ea1]; [rewrite E0, EW in UW; exfalso; exact (UW eq_refl) |].
    assert (E1 : U1 = [] /\ U2 = []) by (rewrite E0 in EU'; destruct U1, U2; try discriminate; split; reflexivity).
    destruct E1 as [-> ->]; simpl in Em; rewrite app_nil_r in Em.
    exact (readd_inline_rev P L C A o CT CS VX r y z F U W n1 n2 a1 D S2 Ha1 I1 _ _ _ _ _ a' m' [] W
             IY HE EF Ea1 Ha' Hm' Rm' LR1 LR2 LR3 ltac:(rewrite Em, E0, app_nil_r; reflexivity) eq_refl).
  + exact (readd_inline P L C A o CT CS VX r y z F U W n1 n2 a1 D S2 Ha1 I1 _ _ _ _ _ a' m' U1 U2
             IY HE EF Ha' Hm' Rm' LR1 LR2 LR3 Em EU').
- destruct (list_case W) as [E0 | [w [W' E0]]].
  + assert (E1 : W1 = [] /\ W2 = []) by (rewrite E0 in EW; destruct W1, W2; try discriminate; split; reflexivity).
    destruct E1 as [-> ->]; simpl in Em; rewrite app_nil_r in Em.
    exact (readd_inline P L C A o CT CS VX r y z F U W n1 n2 a1 D S2 Ha1 I1 _ _ _ _ _ a' m' [] U
             IY HE EF Ha' Hm' Rm' LR1 LR2 LR3 ltac:(rewrite Em, E0; simpl; rewrite app_nil_r; reflexivity) eq_refl).
  + destruct Hcase as [EW' | Ea1]; [rewrite EW' in E0; discriminate |].
    exact (readd_inline_rev P L C A o CT CS VX r y z F U W n1 n2 a1 D S2 Ha1 I1 _ _ _ _ _ a' m' W1 W2
             IY HE EF Ea1 Ha' Hm' Rm' LR1 LR2 LR3 Em EW).
- destruct (list_case U) as [E0 | [u [U' E0]]].
  + destruct Hcase as [EW | Ea1]; [rewrite E0, EW in UW; exfalso; exact (UW eq_refl) |].
    assert (E1 : U1 = [] /\ U2 = []) by (rewrite E0 in EU'; destruct U1, U2; try discriminate; split; reflexivity).
    destruct E1 as [-> ->]; simpl in Em; rewrite app_nil_r in Em.
    exact (readd_path_rev P L C A o CT CS VX r y z F U W n1 n2 a1 D S2 Ha1 I1 s e al _ _ _ _ _ a' m' [] W
             IY HE EF Ea1 Ha' Hm' Rm' LR1 LR2 LR3 ltac:(rewrite Em, E0, app_nil_r; reflexivity) eq_refl
             ltac:(intro E; rewrite E, E0 in UW; exfalso; exact (UW eq_refl))).
  + exact (readd_path P L C A o CT CS VX r y z F U W n1 n2 a1 D S2 Ha1 I1 s e al _ _ _ _ _ a' m' U1 U2
             IY HE EF Ha' Hm' Rm' LR1 LR2 LR3 Em EU' ltac:(rewrite E0; discriminate)).
- destruct (list_case W) as [E0 | [w [W' E0]]].
  + assert (E1 : W1 = [] /\ W2 = []) by (rewrite E0 in EW; destruct W1, W2; try discriminate; split; reflexivity).
    destruct E1 as [-> ->]; simpl in Em; rewrite app_nil_r in Em.
    exact (readd_path P L C A o CT CS VX r y z F U W n1 n2 a1 D S2 Ha1 I1 s e al _ _ _ _ _ a' m' [] U
             IY HE EF Ha' Hm' Rm' LR1 LR2 LR3 ltac:(rewrite Em, E0; simpl; rewrite app_nil_r; reflexivity) eq_refl
             ltac:(intro E; rewrite E, E0 in UW; exfalso; exact (UW eq_refl))).
  + destruct Hcase as [EW' | Ea1]; [rewrite EW' in E0; discriminate |].
    exact (readd_path_rev P L C A o CT CS VX r y z F U W n1 n2 a1 D S2 Ha1 I1 s e al _ _ _ _ _ a' m' W1 W2
             IY HE EF Ea1 Ha' Hm' Rm' LR1 LR2 LR3 Em EW ltac:(rewrite E0; discriminate)).
Qed.

(** n1 が c0（単独でない Circuit）で W = [] の耳。n1 は outermost ではありえない *)
Lemma ear_c0 (r y z : Point) (F U : list Line) (n1 n2 : Circuit) :
  ear_data (Pr P L r) (Lr P L r) (Cr P L C r) y z F U [] n1 n2 -> In [n2] A -> realizable P L C A o.
Proof.
intros D S2.
assert (Hn1 : In n1 C) by exact (proj1 (proj1 (In_Cr P L C r n1) (ed_n1 _ _ _ _ _ _ _ _ _ _ D))).
assert (No : n1 <> o).
{ intro E.
  assert (Nd : NoDup (map fst (F ++ U))).
  { apply (rot_nodup_fst n1); [exact (ed_R1 _ _ _ _ _ _ _ _ _ _ D) |].
    rewrite E; destruct CT as [_ [_ [_ Oc]]]; exact (o_nodup o Oc). }
  assert (Eyz : y = z) by exact (walk_W P L C A o CT CS VX r y z F U [] n1 n2 D).
  assert (WU := walk_U P L C A o CT CS VX r y z F U [] n1 n2 D).
  assert (UW := ed_UW _ _ _ _ _ _ _ _ _ _ D).
  destruct U as [| u U']; [exfalso; exact (UW eq_refl) |].
  assert (WF := ed_walk _ _ _ _ _ _ _ _ _ _ D).
  destruct F as [| f F']; [exfalso; exact (ed_ne _ _ _ _ _ _ _ _ _ _ D eq_refl) |].
  simpl in WU, WF; rewrite map_app in Nd.
  apply (nodup_app_disj _ _ Nd y); [simpl; left; exact (proj1 WF) |].
  simpl; left; rewrite (proj1 WU); exact (eq_sym Eyz). }
destruct CS as [_ [_ [_ [_ [CA _]]]]].
destruct (CA n1 Hn1 No) as [a1 [I1 Ha1]].
exact (ear_step r y z F U [] n1 n2 a1 D S2 Ha1 I1 (or_introl eq_refl)).
Qed.

End Step.

(** ** 主定理 *)

Theorem PLCA_realizable_n (n : nat) : forall P L C A o, length L = n ->
  PLCAplanarity_condition P L C A o -> realizable P L C A o.
Proof.
induction n as [n IHn] using lt_wf_ind.
intros P L C A o En Cond; assert (Cond' := Cond); destruct Cond' as [CT [CS [VX [CN EU]]]].
assert (IH : forall P' L' C' A' o', length L' < length L ->
          PLCAplanarity_condition P' L' C' A' o' -> realizable P' L' C' A' o')
  by (intros P' L' C' A' o' Lt; apply (IHn (length L')); [lia | reflexivity]).
destruct (stage3 P L C A o CT CS VX CN EU) as [r [c0 [Hr [Hc0 [NS [Sole [Ho [Ear | Cyc]]]]]]]].
- destruct Ear as [y [z [F [U [W [n1 [n2 [D Hc]]]]]]]].
  assert (Ne := ed_ne12 _ _ _ _ _ _ _ _ _ _ D).
  destruct Hc as [[N1 N2] | [[E1 EW] | [E2 EU0]]].
  + exact (ear_step P L C A o CT CS VX CN EU IH r y z F U W n1 n2 [n1] D
             (Sole n2 (ed_n2 _ _ _ _ _ _ _ _ _ _ D) N2) (Sole n1 (ed_n1 _ _ _ _ _ _ _ _ _ _ D) N1)
             (or_introl eq_refl) (or_intror eq_refl)).
  + subst W.
    exact (ear_c0 P L C A o CT CS VX CN EU IH r y z F U n1 n2 D
             (Sole n2 (ed_n2 _ _ _ _ _ _ _ _ _ _ D) ltac:(intro E; apply Ne; rewrite E1, E; reflexivity))).
  + subst U.
    exact (ear_c0 P L C A o CT CS VX CN EU IH r z y (reverse_linelist F) W n2 n1
             (ear_rev (Pr P L r) (Lr P L r) (Cr P L C r) y z F W n1 n2 D)
             (Sole n1 (ed_n1 _ _ _ _ _ _ _ _ _ _ D) ltac:(intro E; apply Ne; rewrite E2, E; reflexivity))).
- destruct Cyc as [g [Hg [Ngc [Hall [NDg [Rc0 [Cov Len]]]]]]].
  destruct (In_dec (list_eq_dec eq_dline_dec) o (Cr P L C r)) as [Io | NIo].
  + assert (Ec := Ho Io); subst c0.
    exact (base_loop P L C A o CT CS VX CN r g Hr Hg Ngc Hall Sole NDg Cov Rc0).
  + assert (Nc0 : c0 <> o) by (intro E; apply NIo; rewrite <- E; exact Hc0).
    assert (Hc0C : In c0 C) by exact (proj1 (proj1 (In_Cr P L C r c0) Hc0)).
    assert (CA := CS); destruct CA as [_ [_ [_ [_ [CA _]]]]].
    destruct (CA c0 Hc0C Nc0) as [a0 [I0 Ha0]].
    assert (Na0 : a0 <> [c0]) by (intro E; apply NS; unfold sole; rewrite <- E; exact Ha0).
    assert (Sg : In [g] A) by exact (Sole g Hg Ngc).
    assert (Ncg : c0 <> g) by (intro E; apply Ngc; symmetry; exact E).
    assert (Cond3 := reduce_loop_condition P L C A o CT CS VX CN EU r c0 g a0 Hall Hc0 Hg Ncg Sg Ha0 I0 Na0 Len).
    destruct (IH _ _ _ _ _ (L3_lt P L C A o CT CS r g Hg) Cond3) as [P' [L' [C' [A' [o' [IY HE]]]]]].
    exact (readd_loop P L C A o CT CS VX r c0 g a0 Hc0 Hg Ncg Sg Ha0 I0 NDg Cov Rc0 _ _ _ _ _ IY HE).
Qed.

(** 平面性の条件を満たす PLCA 式は、I で作れる式と ≈'（PLCAeq2）の意味で等しい *)
Theorem PLCA_realizable (P : list Point) (L : list Line) (C : list Circuit) (A : list Area) (o : Circuit) :
  PLCAplanarity_condition P L C A o ->
  exists P0 L0 C0 A0 o0, I P0 L0 C0 A0 o0 /\ PLCAeq2 P0 L0 C0 A0 o0 P L C A o.
Proof. exact (PLCA_realizable_n (length L) P L C A o eq_refl). Qed.
