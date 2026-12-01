(** * B の段階 4：耳を足し戻すと元の式と同値になる

    Y' が I で作れて Y' ≈' X'（X' は耳を外した式）のとき、Y' に add_inpath（F が 2 本以上）または
    add_inline（F が 1 本）を使った Y は Y ≈' X。
    Y' の側でつないだ Circuit m' は m = U ++ W の回転で、ここでは W が途切れずに並ぶ（m' = U2 ++ W ++ U1、U = U1 ++ U2）場合を扱う。 *)

From Stdlib Require Import List Relations Lia Permutation Arith.
From PLCA Require Import EqIn Rotate SetRemove PLCAobject PLCAtrail PLCApath PLCAconstraints PLCAconsistency.
From PLCA Require Import PLCAvertex PLCAplanar Graph MapEuler Split Ear Components EarDelete EarFace Removable.
From PLCA Require Import Stage3 Stage4 Reduce PLCAeq2 ReAddBase InductivePLCA.
Import ListNotations.

(** ** walk の補題 *)

Lemma walk_rev (a b : Point) (F : list Line) : walk a F b -> walk b (reverse_linelist F) a.
Proof.
revert a; induction F as [| d F IH]; intros a W; simpl in W; [subst; reflexivity |].
destruct W as [Ed W]; rewrite reverse_linelist_cons.
apply (walk_app _ (snd d)); [exact (IH _ W) | destruct d; simpl in *; subst; split; reflexivity].
Qed.

Lemma walk_last (a b : Point) (A : list Line) (t : Line) : walk a (A ++ [t]) b -> snd t = b.
Proof. intro W; destruct (walk_app_inv _ _ _ _ W) as [q [_ [_ E]]]; exact E. Qed.

(** 閉じた列 A ++ B で、A が a から b への walk なら、B は b から a への walk *)
Lemma closed_split_walk (A B : list Line) (a b : Point) :
  (forall u v, cyc_next (A ++ B) u v -> snd u = fst v) -> 2 <= length (A ++ B) ->
  walk a A b -> A <> [] -> walk b B a.
Proof.
intros Cl Len WA NA.
destruct (list_case A) as [EA | [h [A' EA]]]; [contradiction |].
assert (Ea : fst h = a) by (rewrite EA in WA; exact (proj1 WA)).
destruct (@exists_last _ A NA) as [A0 [t Et]].
assert (Eb : snd t = b) by (rewrite Et in WA; exact (walk_last _ _ _ _ WA)).
destruct (list_case B) as [EB | [hb [B' EB]]].
- subst B; simpl; rewrite app_nil_r in Cl, Len.
  rewrite <- Eb, <- Ea; apply Cl.
  destruct A0 as [| a0 A0]; [rewrite Et in Len; simpl in Len; lia |].
  rewrite EA in Et; injection Et as Eh Et; subst a0. right; exists A0; rewrite EA, Et; reflexivity.
- assert (W := walk_adj hb B' ltac:(intros u v [x [y E]]; apply Cl; apply cyc_next_adj; exists (A ++ x), y; rewrite EB, E, <- app_assoc; reflexivity)).
  rewrite <- EB in W.
  assert (E1 : snd t = fst hb) by (apply Cl; apply cyc_next_adj; exists A0, B'; rewrite Et, EB, <- app_assoc; reflexivity).
  assert (E2 : snd (last B hb) = fst h).
  { destruct (@exists_last _ B ltac:(rewrite EB; discriminate)) as [B0 [tb Etb]].
    rewrite Etb, last_last. apply Cl. right; exists (A' ++ B0); rewrite EA, Etb; simpl; rewrite <- app_assoc; reflexivity. }
  rewrite E1 in Eb; rewrite E2, Ea in W; rewrite <- Eb; exact W.
Qed.

(** 位置で言った「向きを無視して異なる」は、部分の列にも受け継がれる *)
Lemma distinct_mid (K K1 K2 K3 : list Line) :
  (forall A B d e, K = A ++ d :: B -> In e (A ++ B) -> ~ eq_ul e d) -> K = K1 ++ K2 ++ K3 ->
  forall A B d e, K2 = A ++ d :: B -> In e (A ++ B) -> ~ eq_ul e d.
Proof.
intros Dist EK A B d e E2 He; apply (Dist (K1 ++ A) (B ++ K3) d e).
- rewrite EK, E2, <- !app_assoc; reflexivity.
- apply in_app_or in He; destruct He as [He | He]; apply in_or_app; [left; apply in_or_app; now right | right; apply in_or_app; now left].
Qed.

Lemma filter_split_perm {X : Type} (f : X -> bool) (l : list X) :
  Permutation l (filter f l ++ filter (fun x => negb (f x)) l).
Proof.
induction l as [| a l IH]; simpl; [reflexivity |].
destruct (f a); simpl; [constructor; exact IH |].
eapply Permutation_trans; [apply perm_skip, IH | apply Permutation_middle].
Qed.

Lemma listR_LIn (K K' : list Line) (d : Line) : listR eq_ul K K' -> LIn d K -> LIn d K'.
Proof.
intros R H; apply LIn_cases in H.
assert (Gen : forall x, In x K -> eq_ul d x -> LIn d K').
{ intros x Hx U; destruct (listR_in _ K K' x R Hx) as [y' [_ [_ [Hy [Rxy _]]]]].
  apply (In_LIn_eq_ul d y' K' Hy), (eq_ul_trans _ _ _ U Rxy). }
destruct H as [H | H]; [apply (Gen d H); constructor | apply (Gen _ H); constructor 2; reflexivity].
Qed.

Section ReAdd.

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
Local Notation Ip := (tl (map fst F)).

Lemma PMX : PreMap P L C.
Proof. exact (plca_premap P L C A o CT CS VX). Qed.

Lemma closedK (c : list Line) (n : Circuit) : In n C -> Rot n c -> forall u v, cyc_next c u v -> snd u = fst v.
Proof. intros Hn R u v H; exact (pm_closed _ _ _ PMX n u v Hn (cyc_next_Rot _ _ _ _ (Rot_sym _ _ R) H)). Qed.

Lemma lenK (c : list Line) (n : Circuit) : In n C -> Rot n c -> 2 <= length c.
Proof. intros Hn R; rewrite <- (Permutation_length (RotPerm _ _ R)); exact (pm_len _ _ _ PMX n Hn). Qed.

Lemma walk_U : walk z U y.
Proof.
apply (closed_split_walk F U y z (closedK _ n1 (Hn1 P L C r y z F U W n1 n2 D) (R1 P L C r y z F U W n1 n2 D))
         (lenK _ n1 (Hn1 P L C r y z F U W n1 n2 D) (R1 P L C r y z F U W n1 n2 D))
         (Wk P L C r y z F U W n1 n2 D) (Fne P L C r y z F U W n1 n2 D)).
Qed.

Lemma walk_W : walk y W z.
Proof.
apply (closed_split_walk (reverse_linelist F) W z y (closedK _ n2 (Hn2 P L C r y z F U W n1 n2 D) (R2 P L C r y z F U W n1 n2 D))
         (lenK _ n2 (Hn2 P L C r y z F U W n1 n2 D) (R2 P L C r y z F U W n1 n2 D))
         (walk_rev _ _ _ (Wk P L C r y z F U W n1 n2 D))).
intro E; apply (Fne P L C r y z F U W n1 n2 D).
destruct F as [| f F']; [reflexivity | rewrite reverse_linelist_cons in E; destruct (reverse_linelist F'); discriminate].
Qed.

(** 局所的な名前 *)
Let D' := D.
Lemma NDF' : NoDup (map fst F). Proof. exact (NDF P L C r y z F U W n1 n2 D). Qed.
Lemma Nz' : ~ In z Ip. Proof. exact (Nz P L C r y z F U W n1 n2 D). Qed.
Lemma UD' : forall A0 B d x, F = A0 ++ d :: B -> In x (A0 ++ B) -> ~ eq_ul x d. Proof. exact (UD P L C r y z F U W n1 n2 D). Qed.
Lemma FL' (d : Line) : In d F -> LIn d L.
Proof. intro H; exact (proj1 (proj1 (LIn_Lr P L C A o CS r d) (FLr P L C r y z F U W n1 n2 D d H))). Qed.
Lemma Wk' : walk y F z. Proof. exact (Wk P L C r y z F U W n1 n2 D). Qed.

Lemma NL (d : Line) : LIn d L -> fst d <> snd d.
Proof.
intro H; apply LIn_cases in H; destruct H as [H | H]; [exact (pm_noloop _ _ _ PMX d H) |].
assert (N := pm_noloop _ _ _ PMX _ H); destruct d; unfold reverse in N; simpl in *; congruence.
Qed.

Lemma m_L (d : Line) : In d m -> LIn d L.
Proof.
intro H; apply in_app_or in H; destruct H as [H | H].
- exact (pm_CL _ _ _ PMX n1 d (Hn1 P L C r y z F U W n1 n2 D) (in_n1 P L C r y z F U W n1 n2 D d ltac:(apply in_or_app; now right))).
- exact (pm_CL _ _ _ PMX n2 d (Hn2 P L C r y z F U W n1 n2 D) (in_n2 P L C r y z F U W n1 n2 D d ltac:(apply in_or_app; now right))).
Qed.

Lemma Dm : forall A0 B d e, m = A0 ++ d :: B -> In e (A0 ++ B) -> ~ eq_ul e d.
Proof. exact (m_distinct _ _ _ (Cr_two_sided P L C A o CT r) y z F U W n1 n2 D). Qed.

(** 点の並べ替え：P は途中の点 Ip と P2 を並べたもの *)
Lemma I_sub_P (p : Point) : In p Ip -> In p P.
Proof.
intro H; destruct (list_case F) as [EF | [f [F' EF]]]; [rewrite EF in H; destruct H |].
rewrite EF in H; simpl in H; apply in_map_iff in H; destruct H as [f' [<- Hf']].
apply (pt_P P L C A o CT CS VX _ f' (FL' f' ltac:(rewrite EF; now right))); left; reflexivity.
Qed.

Lemma perm_P : Permutation P (Ip ++ P2 P F).
Proof.
assert (NDI : NoDup Ip).
{ assert (N := NDF'); destruct (list_case F) as [EF | [f [F' EF]]]; rewrite EF in N |- *; [constructor | simpl in N |- *; apply NoDup_cons_iff in N; tauto]. }
set (f := fun p => if in_dec Nat.eq_dec p Ip then true else false).
eapply Permutation_trans; [apply (filter_split_perm f P) |].
apply Permutation_app.
- apply NoDup_Permutation; [apply NoDup_filter, (pm_NoDupP _ _ _ PMX) | exact NDI |].
  intro p; unfold f; rewrite filter_In; destruct (in_dec Nat.eq_dec p Ip); split; try tauto.
  + intro H; split; [apply I_sub_P, H | reflexivity].
  + intros [_ X]; discriminate.
- unfold P2, P'; apply Permutation_refl'; apply filter_ext; intro p; unfold f; destruct (in_dec Nat.eq_dec p Ip); reflexivity.
Qed.

(** Line の並べ替え：L は F の Line（L にある向き）と L2 を並べたもの *)
Definition cf (d : Line) : Line := if in_dec eq_dline_dec d L then d else reverse d.

Lemma cf_ul (d : Line) : eq_ul d (cf d).
Proof. unfold cf; destruct (in_dec eq_dline_dec d L); [constructor | constructor 2; reflexivity]. Qed.

Lemma cf_in (d : Line) : LIn d L -> In (cf d) L.
Proof. intro H; unfold cf; destruct (in_dec eq_dline_dec d L) as [Y | N]; [exact Y |]; destruct (LIn_cases _ _ H); [contradiction | assumption]. Qed.

Lemma nodup_map_cf : forall F0, (forall A0 B d x, F0 = A0 ++ d :: B -> In x (A0 ++ B) -> ~ eq_ul x d) -> NoDup (map cf F0).
Proof.
induction F0 as [| d B IH]; intro U0; simpl; constructor.
- intro H; apply in_map_iff in H; destruct H as [x [Ex Hx]].
  apply (U0 [] B d x eq_refl Hx).
  apply (eq_ul_trans _ _ _ (cf_ul x)); rewrite Ex; apply eq_ul_sym, cf_ul.
- apply IH; intros A0 B' d' x E Hx; apply (U0 (d :: A0) B' d' x); [rewrite E; reflexivity | simpl; now right].
Qed.

Lemma forall2_cf : forall K, Forall2 eq_ul K (map cf K).
Proof. induction K as [| f K IH]; simpl; constructor; [apply cf_ul | exact IH]. Qed.

Definition fF (l : Line) : bool := if LIn_dec l F then true else false.

Lemma perm_L : Permutation L (filter fF L ++ L2 L F).
Proof.
eapply Permutation_trans; [apply (filter_split_perm fF L) |].
apply Permutation_app_head; unfold L2, L'; apply Permutation_refl'; apply filter_ext; intro l; unfold fF; destruct (LIn_dec l F); reflexivity.
Qed.

Lemma perm_fF : Permutation (filter fF L) (map cf F).
Proof.
apply NoDup_Permutation; [apply NoDup_filter, (pm_NoDupL _ _ _ PMX) | apply nodup_map_cf, UD' |].
intro l; rewrite filter_In, in_map_iff; unfold fF; split.
+ intros [Hl X]; destruct (LIn_dec l F) as [HF | _]; [| discriminate].
  apply LIn_cases in HF; destruct HF as [HF | HF].
  * exists l; split; [unfold cf; destruct (in_dec eq_dline_dec l L); [reflexivity | contradiction] | exact HF].
  * exists (reverse l); split; [| exact HF]. unfold cf; destruct (in_dec eq_dline_dec (reverse l) L) as [Y | _].
    -- apply (pm_ulL _ _ _ PMX _ _ Y Hl); constructor 2; apply reverse_reverse'.
    -- apply reverse_reverse'.
+ intros [f [<- Hf]]; split; [exact (cf_in f (FL' f Hf)) |].
  destruct (LIn_dec (cf f) F) as [_ | N]; [reflexivity | exfalso; apply N].
  apply (In_LIn_eq_ul (cf f) f F Hf (eq_ul_sym _ _ (cf_ul f))).
Qed.

Lemma listR_F : listR eq_ul F (filter fF L).
Proof. exists (map cf F); split; [exact perm_fF | apply forall2_cf]. Qed.

(** C と A の並べ替え *)
Lemma perm_C : Permutation C (n2 :: n1 :: remove (list_eq_dec eq_dline_dec) n2 (remove (list_eq_dec eq_dline_dec) n1 C)).
Proof.
assert (NDC := pm_NoDupC _ _ _ PMX).
assert (H1 := Hn1 P L C r y z F U W n1 n2 D); assert (H2 := Hn2 P L C r y z F U W n1 n2 D).
assert (Ne' := Ne P L C r y z F U W n1 n2 D).
eapply Permutation_trans; [apply (perm_remove_cons (list_eq_dec eq_dline_dec) n1 C NDC H1) |].
eapply Permutation_trans; [apply perm_skip, (perm_remove_cons (list_eq_dec eq_dline_dec) n2 _ (NoDup_remove_gen _ _ _ NDC) (in_in_remove _ _ (not_eq_sym Ne') H2)) |].
apply perm_swap.
Qed.

Lemma perm_A : Permutation A ([n2] :: a1 :: remove eq_listcircuit_dec [n2] (remove eq_listcircuit_dec a1 A)).
Proof.
assert (NDA := NoDup_A P L C A o CS).
assert (Na := a1_ne_n2 P L C r y z F U W n1 n2 a1 D I1).
eapply Permutation_trans; [apply (perm_remove_cons eq_listcircuit_dec a1 A NDA Ha1) |].
eapply Permutation_trans; [apply perm_skip, (perm_remove_cons eq_listcircuit_dec [n2] _ (NoDup_remove_gen _ _ _ NDA) (in_in_remove _ _ (not_eq_sym Na) S2)) |].
apply perm_swap.
Qed.

(** ** add_inpath で足し戻す（F が 2 本以上） *)

Theorem readd_path (s e : Point) (al : list Line)
  (P' : list Point) (L' : list Line) (C' : list Circuit) (A' : list Area) (o' : Circuit)
  (a' : Area) (m' : Circuit) (U1 U2 : list Line) :
  I P' L' C' A' o' ->
  PLCAeq2 P' L' C' A' o' (P2 P F) (L2 L F) (C2 C U W n1 n2) (A2 A U W n1 n2 a1) o ->
  F = (y, s) :: al ++ [(e, z)] ->
  In a' A' -> In m' a' -> Rot m' m ->
  listR Rot (set_remove eq_listline_dec m' a') (remove eq_listline_dec n1 a1) ->
  listR (listR Rot) (set_remove eq_listcircuit_dec a' A') (remove eq_listcircuit_dec [n2] (remove eq_listcircuit_dec a1 A)) ->
  listR Rot (set_remove eq_listline_dec m' C') (remove (list_eq_dec eq_dline_dec) n2 (remove (list_eq_dec eq_dline_dec) n1 C)) ->
  m' = U2 ++ W ++ U1 -> U = U1 ++ U2 -> U <> [] ->
  exists P0 L0 C0 A0 o0, I P0 L0 C0 A0 o0 /\ PLCAeq2 P0 L0 C0 A0 o0 P L C A o.
Proof.
intros HI HE EF Ha' Hm' Rm Ra RA RC Em' EUs NU.
destruct HE as (PmP & RL & _ & _ & Ro).
(* walk *)
assert (WU := walk_U); rewrite EUs in WU; destruct (walk_app_inv _ _ _ _ WU) as [x [W1 W2]].
assert (WW := walk_W).
(* 向きを無視した区別と、輪にならないこと *)
assert (Em : m = U1 ++ U2 ++ W) by (rewrite EUs, <- app_assoc; reflexivity).
assert (NLm : forall d, In d m -> fst d <> snd d) by (intros d Hd; exact (NL d (m_L d Hd))).
assert (InU1 : forall d, In d U1 -> In d m) by (intros d Hd; rewrite Em; apply in_or_app; now left).
assert (InU2 : forall d, In d U2 -> In d m) by (intros d Hd; rewrite Em; apply in_or_app; right; apply in_or_app; now left).
assert (InW : forall d, In d W -> In d m) by (intros d Hd; apply in_or_app; now right).
destruct (walk_trail x y U2 W2 (distinct_mid m U1 U2 W Dm Em) (fun d H => NLm d (InU2 d H))) as [pxy T1].
destruct (walk_trail y z W WW (distinct_mid m (U1 ++ U2) W [] Dm ltac:(rewrite Em, app_nil_r, app_assoc; reflexivity)) (fun d H => NLm d (InW d H))) as [pyz T2].
destruct (walk_trail z x U1 W1 (distinct_mid m [] U1 (U2 ++ W) Dm Em) (fun d H => NLm d (InU1 d H))) as [pzx T3].
(* 新しい道 *)
assert (WF := Wk'); rewrite EF in WF; destruct WF as [_ WF]; simpl in WF.
destruct (walk_app_inv _ _ _ _ WF) as [q [Wal [Eq _]]]; simpl in Eq; subst q.
assert (EI : Ip = map fst al ++ [e]) by (rewrite EF; simpl; rewrite map_app; reflexivity).
assert (NDI : NoDup Ip) by (assert (N := NDF'); rewrite EF in N |- *; simpl in N |- *; apply NoDup_cons_iff in N; tauto).
assert (SP : simplepath s e (map fst al ++ [e]) al) by (apply walk_simplepath; [exact Wal | rewrite <- EI; exact NDI]).
assert (Lp := ed_loop _ _ _ _ _ _ _ _ _ _ D).
assert (Lal : y = z -> al <> []) by (intros E0 E1; assert (X := Lp E0); rewrite EF, E1 in X; simpl in X; lia).
assert (C1 : 1 <= length (al ++ W)).
{ destruct (list_case W) as [E0 | [w [W' E0]]]; [| rewrite E0, length_app; simpl; lia].
  rewrite E0 in WW; simpl in WW; destruct (list_case al) as [E1 | [a0 [al' E1]]]; [exfalso; exact (Lal WW E1) | rewrite E1; simpl; lia]. }
assert (C2' : 1 <= length (U2 ++ U1)) by (destruct (list_case U) as [E0 | [u [U' E0]]]; [contradiction |]; rewrite EUs in E0;
  assert (Le := f_equal (@length _) E0); rewrite length_app in Le |- *; simpl in Le; lia).
assert (C3 : y <> z \/ s <> e).
{ destruct (Nat.eq_dec y z) as [E0 | N0]; [right | left; exact N0].
  destruct (list_case al) as [E1 | [a0 [al' E1]]]; [exfalso; exact (Lal E0 E1) |].
  rewrite E1 in Wal; destruct Wal as [Ea0 _]. intro E2; subst e.
  rewrite EI, E1 in NDI; simpl in NDI; apply NoDup_cons_iff in NDI; destruct NDI as [N1 _].
  apply N1; rewrite Ea0; apply in_or_app; right; now left. }
assert (C4 : forall p, In p (map fst al ++ [e]) -> ~ In p P').
{ intros p Hp Hp'. apply (Permutation_in _ PmP) in Hp'. apply In_P' in Hp'. apply (proj2 Hp'); rewrite EI; exact Hp. }
assert (Ha'' : In (U2 ++ W ++ U1) a') by (rewrite <- Em'; exact Hm').
assert (Y := add_inpath P' L' C' A' o' a' x y z s e (map fst al ++ [e]) pxy pyz pzx al U2 W U1 HI Ha' Ha'' T1 T2 T3 SP C1 C2' C3 C4).
assert (RF : reverse_linelist F = (z, e) :: reverse_linelist al ++ [(s, y)]) by (rewrite EF, reverse_linelist_cons, reverse_linelist_app; reflexivity).
assert (Rnew1 : Rot ((s, y) :: W ++ (z, e) :: reverse_linelist al) n2).
{ apply (Rot_trans _ (reverse_linelist F ++ W)); [| apply Rot_sym, (R2 P L C r y z F U W n1 n2 D)].
  rewrite RF. replace (((z, e) :: reverse_linelist al ++ [(s, y)]) ++ W) with (((z, e) :: reverse_linelist al) ++ ((s, y) :: W))
    by (simpl; rewrite <- app_assoc; reflexivity).
  exact (Rot_app ((s, y) :: W) ((z, e) :: reverse_linelist al)). }
assert (Rnew2 : Rot (U2 ++ ((y, s) :: al) ++ (e, z) :: U1) n1).
{ apply (Rot_trans _ (F ++ U)); [| apply Rot_sym, (R1 P L C r y z F U W n1 n2 D)].
  rewrite EUs, EF.
  replace (U2 ++ ((y, s) :: al) ++ (e, z) :: U1) with (U2 ++ (((y, s) :: al ++ [(e, z)]) ++ U1)) by (simpl; rewrite <- app_assoc; reflexivity).
  replace (((y, s) :: al ++ [(e, z)]) ++ U1 ++ U2) with ((((y, s) :: al ++ [(e, z)]) ++ U1) ++ U2) by (rewrite <- app_assoc; reflexivity).
  rewrite (app_assoc _ U1 U2); exact (Rot_app U2 (((y, s) :: al ++ [(e, z)]) ++ U1)). }
eexists; eexists; eexists; eexists; eexists; split; [exact Y |].
rewrite <- Em'.
split; [| split; [| split; [| split]]].
- (* P *)
  eapply Permutation_trans; [| apply Permutation_sym, perm_P].
  rewrite EI; apply Permutation_app_head; exact PmP.
- (* L *)
  apply (listR_perm_l _ (F ++ L')).
  + apply (listR_perm_r _ _ (filter fF L ++ L2 L F)); [apply listR_app; [exact listR_F | exact RL] | apply Permutation_sym, perm_L].
  + rewrite EF; simpl; apply perm_skip.
    rewrite <- app_assoc; simpl; first [apply Permutation_middle | apply Permutation_sym, Permutation_middle].
- (* C *)
  eapply listR_perm_r; [| exact (Permutation_sym perm_C)].
  apply listR_cons; [exact Rnew1 | apply listR_cons; [exact Rnew2 | exact RC]].
- (* A *)
  eapply listR_perm_r; [| exact (Permutation_sym perm_A)].
  apply listR_cons; [apply listR_cons; [exact Rnew1 | apply listR_nil] | apply listR_cons; [| exact RA]].
  apply (listR_perm_r _ _ (n1 :: remove eq_listline_dec n1 a1)); [| apply Permutation_sym, perm_remove_cons; [exact (a1_nodup L C A o CT a1 Ha1) | exact I1]].
  apply listR_cons; [exact Rnew2 | exact Ra].
- exact Ro.
Qed.

(** ** add_inline で足し戻す（F が 1 本） *)

Theorem readd_inline
  (P' : list Point) (L' : list Line) (C' : list Circuit) (A' : list Area) (o' : Circuit)
  (a' : Area) (m' : Circuit) (U1 U2 : list Line) :
  I P' L' C' A' o' ->
  PLCAeq2 P' L' C' A' o' (P2 P F) (L2 L F) (C2 C U W n1 n2) (A2 A U W n1 n2 a1) o ->
  F = [(y, z)] ->
  In a' A' -> In m' a' -> Rot m' m ->
  listR Rot (set_remove eq_listline_dec m' a') (remove eq_listline_dec n1 a1) ->
  listR (listR Rot) (set_remove eq_listcircuit_dec a' A') (remove eq_listcircuit_dec [n2] (remove eq_listcircuit_dec a1 A)) ->
  listR Rot (set_remove eq_listline_dec m' C') (remove (list_eq_dec eq_dline_dec) n2 (remove (list_eq_dec eq_dline_dec) n1 C)) ->
  m' = U2 ++ W ++ U1 -> U = U1 ++ U2 ->
  exists P0 L0 C0 A0 o0, I P0 L0 C0 A0 o0 /\ PLCAeq2 P0 L0 C0 A0 o0 P L C A o.
Proof.
intros HI HE EF Ha' Hm' Rm Ra RA RC Em' EUs.
destruct HE as (PmP & RL & _ & _ & Ro).
assert (WU := walk_U); rewrite EUs in WU; destruct (walk_app_inv _ _ _ _ WU) as [x [W1 W2]].
assert (WW := walk_W).
assert (Em : m = U1 ++ U2 ++ W) by (rewrite EUs, <- app_assoc; reflexivity).
assert (NLm : forall d, In d m -> fst d <> snd d) by (intros d Hd; exact (NL d (m_L d Hd))).
assert (InU1 : forall d, In d U1 -> In d m) by (intros d Hd; rewrite Em; apply in_or_app; now left).
assert (InU2 : forall d, In d U2 -> In d m) by (intros d Hd; rewrite Em; apply in_or_app; right; apply in_or_app; now left).
assert (InW : forall d, In d W -> In d m) by (intros d Hd; apply in_or_app; now right).
destruct (walk_trail x y U2 W2 (distinct_mid m U1 U2 W Dm Em) (fun d H => NLm d (InU2 d H))) as [pxy T1].
destruct (walk_trail y z W WW (distinct_mid m (U1 ++ U2) W [] Dm ltac:(rewrite Em, app_nil_r, app_assoc; reflexivity)) (fun d H => NLm d (InW d H))) as [pyz T2].
destruct (walk_trail z x U1 W1 (distinct_mid m [] U1 (U2 ++ W) Dm Em) (fun d H => NLm d (InU1 d H))) as [pzx T3].
assert (H1 := Hn1 P L C r y z F U W n1 n2 D); assert (H2 := Hn2 P L C r y z F U W n1 n2 D).
assert (Len1 : 3 <= length (F ++ U)) by (destruct (circ_trail L C A o CT n1 H1) as [_ [_ [_ Le]]]; assert (E0 := Permutation_length (RotPerm _ _ (R1 P L C r y z F U W n1 n2 D))); unfold Circuit, Line, Point in *; lia).
assert (Len2 : 3 <= length (reverse_linelist F ++ W)) by (destruct (circ_trail L C A o CT n2 H2) as [_ [_ [_ Le]]]; assert (E0 := Permutation_length (RotPerm _ _ (R2 P L C r y z F U W n1 n2 D))); unfold Circuit, Line, Point in *; lia).
rewrite EF in Len1, Len2; simpl in Len1, Len2.
assert (C1 : 2 <= length W) by (unfold Line, Point in *; lia).
assert (C2' : 2 <= length (U2 ++ U1)) by (rewrite EUs in Len1; rewrite length_app in Len1 |- *; unfold Line, Point in *; lia).
assert (Nyz : y <> z) by (exact (NL (y, z) (FL' (y, z) ltac:(rewrite EF; now left)))).
assert (NL' : ~ LIn (y, z) L').
{ intro X; apply (listR_LIn _ _ _ RL) in X. apply L'_LIn in X; apply (proj2 X), In_LIn; rewrite EF; now left. }
assert (Ha'' : In (U2 ++ W ++ U1) a') by (rewrite <- Em'; exact Hm').
assert (Y := add_inline P' L' C' A' o' a' x y z pxy pyz pzx U2 W U1 HI Ha' Ha'' T1 T2 T3 NL' Nyz C1 C2').
assert (Rnew1 : Rot ((z, y) :: W) n2).
{ apply Rot_sym; assert (R := R2 P L C r y z F U W n1 n2 D); rewrite EF in R; exact R. }
assert (Rnew2 : Rot (U2 ++ (y, z) :: U1) n1).
{ apply (Rot_trans _ (F ++ U)); [| apply Rot_sym, (R1 P L C r y z F U W n1 n2 D)].
  rewrite EUs, EF. change ([(y, z)] ++ U1 ++ U2) with ((y, z) :: U1 ++ U2). change ((y, z) :: U1 ++ U2) with (([(y, z)] ++ U1) ++ U2). exact (Rot_app U2 ([(y, z)] ++ U1)). }
eexists; eexists; eexists; eexists; eexists; split; [exact Y |].
rewrite <- Em'.
split; [| split; [| split; [| split]]].
- eapply Permutation_trans; [exact PmP |]. eapply Permutation_trans; [| apply Permutation_sym, perm_P].
  rewrite EF; reflexivity.
- apply (listR_perm_l _ (F ++ L')).
  + apply (listR_perm_r _ _ (filter fF L ++ L2 L F)); [apply listR_app; [exact listR_F | exact RL] | apply Permutation_sym, perm_L].
  + rewrite EF; reflexivity.
- eapply listR_perm_r; [| exact (Permutation_sym perm_C)].
  apply listR_cons; [exact Rnew1 | apply listR_cons; [exact Rnew2 | exact RC]].
- eapply listR_perm_r; [| exact (Permutation_sym perm_A)].
  apply listR_cons; [apply listR_cons; [exact Rnew1 | apply listR_nil] | apply listR_cons; [| exact RA]].
  apply (listR_perm_r _ _ (n1 :: remove eq_listline_dec n1 a1)); [| apply Permutation_sym, perm_remove_cons; [exact (a1_nodup L C A o CT a1 Ha1) | exact I1]].
  apply listR_cons; [exact Rnew2 | exact Ra].
- exact Ro.
Qed.

(** ** 逆向きに足し戻す（両側とも単独で、Y' の側で W が途切れているとき） *)

Lemma walk_snd (a b : Point) (al : list Line) : walk a al b -> map fst al ++ [b] = a :: map snd al.
Proof.
revert a; induction al as [| d al IH]; intros a Wa; simpl in Wa; [subst; reflexivity |].
destruct Wa as [Ed Wa]; simpl; rewrite (IH _ Wa), Ed; reflexivity.
Qed.

Lemma map_fst_rll (a b : Point) (al : list Line) : walk a al b -> map fst (reverse_linelist al) ++ [a] = rev (map fst al ++ [b]).
Proof.
intro Wa; rewrite (walk_snd a b al Wa); simpl.
unfold reverse_linelist; rewrite map_rev, map_map; f_equal.
Qed.

Lemma cf_rev (f : Line) : LIn f L -> cf (reverse f) = cf f.
Proof.
intro H; unfold cf.
destruct (in_dec eq_dline_dec f L) as [Y | N], (in_dec eq_dline_dec (reverse f) L) as [Y' | N'].
- exfalso; apply (NL f (In_LIn _ _ Y)). assert (E := pm_ulL _ _ _ PMX _ _ Y' Y ltac:(constructor 2; apply reverse_reverse')).
  destruct f; unfold reverse in E; simpl in *; congruence.
- apply reverse_reverse'.
- reflexivity.
- exfalso; destruct (LIn_cases _ _ H); contradiction.
Qed.

Lemma listR_rF : listR eq_ul (reverse_linelist F) (filter fF L).
Proof.
exists (map cf (reverse_linelist F)); split; [| apply forall2_cf].
eapply Permutation_trans; [exact perm_fF |].
assert (E : map cf (reverse_linelist F) = rev (map cf F)).
{ unfold reverse_linelist; rewrite map_rev, map_map; f_equal.
  apply map_ext_in; intros f Hf; apply cf_rev, FL', Hf. }
rewrite E; apply Permutation_rev.
Qed.

Theorem readd_path_rev (s e : Point) (al : list Line)
  (P' : list Point) (L' : list Line) (C' : list Circuit) (A' : list Area) (o' : Circuit)
  (a' : Area) (m' : Circuit) (W1 W2 : list Line) :
  I P' L' C' A' o' ->
  PLCAeq2 P' L' C' A' o' (P2 P F) (L2 L F) (C2 C U W n1 n2) (A2 A U W n1 n2 a1) o ->
  F = (y, s) :: al ++ [(e, z)] -> a1 = [n1] ->
  In a' A' -> In m' a' -> Rot m' m ->
  listR Rot (set_remove eq_listline_dec m' a') (remove eq_listline_dec n1 a1) ->
  listR (listR Rot) (set_remove eq_listcircuit_dec a' A') (remove eq_listcircuit_dec [n2] (remove eq_listcircuit_dec a1 A)) ->
  listR Rot (set_remove eq_listline_dec m' C') (remove (list_eq_dec eq_dline_dec) n2 (remove (list_eq_dec eq_dline_dec) n1 C)) ->
  m' = W2 ++ U ++ W1 -> W = W1 ++ W2 -> W <> [] ->
  exists P0 L0 C0 A0 o0, I P0 L0 C0 A0 o0 /\ PLCAeq2 P0 L0 C0 A0 o0 P L C A o.
Proof.
intros HI HE EF Ea1 Ha' Hm' Rm Ra RA RC Em' EWs NW.
destruct HE as (PmP & RL & _ & _ & Ro).
assert (WW := walk_W); rewrite EWs in WW; destruct (walk_app_inv _ _ _ _ WW) as [x [W1w W2w]].
assert (WU := walk_U).
assert (Em : m = U ++ W1 ++ W2) by (rewrite EWs; reflexivity).
assert (NLm : forall d, In d m -> fst d <> snd d) by (intros d Hd; exact (NL d (m_L d Hd))).
assert (InU : forall d, In d U -> In d m) by (intros d Hd; apply in_or_app; now left).
assert (InW1 : forall d, In d W1 -> In d m) by (intros d Hd; rewrite Em; apply in_or_app; right; apply in_or_app; now left).
assert (InW2 : forall d, In d W2 -> In d m) by (intros d Hd; rewrite Em; apply in_or_app; right; apply in_or_app; now right).
destruct (walk_trail x z W2 W2w (distinct_mid m (U ++ W1) W2 [] Dm ltac:(rewrite Em, app_nil_r, app_assoc; reflexivity)) (fun d H => NLm d (InW2 d H))) as [pxy T1].
destruct (walk_trail z y U WU (distinct_mid m [] U (W1 ++ W2) Dm Em) (fun d H => NLm d (InU d H))) as [pyz T2].
destruct (walk_trail y x W1 W1w (distinct_mid m U W1 W2 Dm Em) (fun d H => NLm d (InW1 d H))) as [pzx T3].
assert (WF := Wk'); rewrite EF in WF; destruct WF as [_ WF]; simpl in WF.
destruct (walk_app_inv _ _ _ _ WF) as [q [Wal [Eq _]]]; simpl in Eq; subst q.
assert (EI : Ip = map fst al ++ [e]) by (rewrite EF; simpl; rewrite map_app; reflexivity).
assert (NDI : NoDup Ip) by (assert (N := NDF'); rewrite EF in N |- *; simpl in N |- *; apply NoDup_cons_iff in N; tauto).
set (ral := reverse_linelist al).
assert (Eap : map fst ral ++ [s] = rev (map fst al ++ [e])) by exact (map_fst_rll s e al Wal).
assert (SP : simplepath e s (map fst ral ++ [s]) ral).
{ apply walk_simplepath; [exact (walk_rev _ _ _ Wal) | rewrite Eap, <- EI; apply NoDup_rev, NDI]. }
assert (Lp := ed_loop _ _ _ _ _ _ _ _ _ _ D).
assert (Lal : y = z -> al <> []) by (intros E0 E1; assert (X := Lp E0); rewrite EF, E1 in X; simpl in X; lia).
assert (Lral : length ral = length al) by (unfold ral, reverse_linelist; rewrite length_rev, length_map; reflexivity).
assert (C1 : 1 <= length (ral ++ U)).
{ destruct (list_case U) as [E0 | [u [U' E0]]]; [| rewrite E0, length_app; simpl; lia].
  rewrite E0 in WU; simpl in WU; destruct (list_case al) as [E1 | [a0 [al' E1]]]; [exfalso; exact (Lal (eq_sym WU) E1) |].
  rewrite length_app, Lral, E1; simpl; lia. }
assert (C2' : 1 <= length (W2 ++ W1)) by (destruct (list_case W) as [E0 | [w [W' E0]]]; [contradiction |]; rewrite EWs in E0;
  assert (Le := f_equal (@length _) E0); rewrite length_app in Le |- *; simpl in Le; lia).
assert (C3 : z <> y \/ e <> s).
{ destruct (Nat.eq_dec y z) as [E0 | N0]; [right | left; intro X; exact (N0 (eq_sym X))].
  destruct (list_case al) as [E1 | [a0 [al' E1]]]; [exfalso; exact (Lal E0 E1) |].
  rewrite E1 in Wal; destruct Wal as [Ea0 _]. intro E2; subst e.
  rewrite EI, E1 in NDI; simpl in NDI; apply NoDup_cons_iff in NDI; destruct NDI as [N1 _].
  apply N1; rewrite Ea0; apply in_or_app; right; now left. }
assert (C4 : forall p, In p (map fst ral ++ [s]) -> ~ In p P').
{ intros p Hp Hp'. apply (Permutation_in _ PmP) in Hp'. apply In_P' in Hp'. apply (proj2 Hp').
  rewrite EI; apply in_rev; rewrite <- Eap; exact Hp. }
assert (Ha'' : In (W2 ++ U ++ W1) a') by (rewrite <- Em'; exact Hm').
assert (Y := add_inpath P' L' C' A' o' a' x z y e s (map fst ral ++ [s]) pxy pyz pzx ral W2 U W1 HI Ha' Ha'' T1 T2 T3 SP C1 C2' C3 C4).
assert (RF : reverse_linelist F = (z, e) :: ral ++ [(s, y)]) by (rewrite EF, reverse_linelist_cons, reverse_linelist_app; reflexivity).
assert (Rrr : reverse_linelist ral = al) by apply reverse_linelist_involutive.
rewrite Rrr in Y.
assert (Rnew1 : Rot ((e, z) :: U ++ (y, s) :: al) n1).
{ apply (Rot_trans _ (F ++ U)); [| apply Rot_sym, (R1 P L C r y z F U W n1 n2 D)].
  rewrite EF. assert (Eq1 : ((y, s) :: al) ++ ((e, z) :: U) = ((y, s) :: al ++ [(e, z)]) ++ U) by (simpl; rewrite <- app_assoc; reflexivity).
  pose proof (Rot_app ((e, z) :: U) ((y, s) :: al)) as R0. rewrite Eq1 in R0. exact R0. }
assert (Rnew2 : Rot (W2 ++ ((z, e) :: ral) ++ (s, y) :: W1) n2).
{ apply (Rot_trans _ (reverse_linelist F ++ W)); [| apply Rot_sym, (R2 P L C r y z F U W n1 n2 D)].
  rewrite RF, EWs.
  replace (W2 ++ ((z, e) :: ral) ++ (s, y) :: W1) with (W2 ++ (((z, e) :: ral ++ [(s, y)]) ++ W1)) by (simpl; rewrite <- app_assoc; reflexivity).
  rewrite (app_assoc _ W1 W2). exact (Rot_app W2 (((z, e) :: ral ++ [(s, y)]) ++ W1)). }
eexists; eexists; eexists; eexists; eexists; split; [exact Y |].
rewrite <- Em'.
split; [| split; [| split; [| split]]].
- eapply Permutation_trans; [| apply Permutation_sym, perm_P].
  apply Permutation_app; [rewrite Eap, EI; apply Permutation_sym, Permutation_rev | exact PmP].
- apply (listR_perm_l _ (reverse_linelist F ++ L')).
  + apply (listR_perm_r _ _ (filter fF L ++ L2 L F)); [apply listR_app; [exact listR_rF | exact RL] | apply Permutation_sym, perm_L].
  + rewrite RF; simpl; apply perm_skip.
    rewrite <- app_assoc; simpl; first [apply Permutation_middle | apply Permutation_sym, Permutation_middle].
- eapply listR_perm_r; [| apply Permutation_sym; eapply Permutation_trans; [exact perm_C | apply perm_swap]].
  apply listR_cons; [exact Rnew1 | apply listR_cons; [exact Rnew2 | exact RC]].
- eapply listR_perm_r; [| apply Permutation_sym; eapply Permutation_trans; [exact perm_A | apply perm_swap]].
  rewrite Ea1 in Ra |- *. simpl in Ra. destruct (eq_listline_dec n1 n1) as [_ | X]; [| congruence].
  apply listR_cons; [apply listR_cons; [exact Rnew1 | apply listR_nil] |].
  apply listR_cons; [apply listR_cons; [exact Rnew2 | exact Ra] | rewrite <- Ea1; exact RA].
- exact Ro.
Qed.

Theorem readd_inline_rev
  (P' : list Point) (L' : list Line) (C' : list Circuit) (A' : list Area) (o' : Circuit)
  (a' : Area) (m' : Circuit) (W1 W2 : list Line) :
  I P' L' C' A' o' ->
  PLCAeq2 P' L' C' A' o' (P2 P F) (L2 L F) (C2 C U W n1 n2) (A2 A U W n1 n2 a1) o ->
  F = [(y, z)] -> a1 = [n1] ->
  In a' A' -> In m' a' -> Rot m' m ->
  listR Rot (set_remove eq_listline_dec m' a') (remove eq_listline_dec n1 a1) ->
  listR (listR Rot) (set_remove eq_listcircuit_dec a' A') (remove eq_listcircuit_dec [n2] (remove eq_listcircuit_dec a1 A)) ->
  listR Rot (set_remove eq_listline_dec m' C') (remove (list_eq_dec eq_dline_dec) n2 (remove (list_eq_dec eq_dline_dec) n1 C)) ->
  m' = W2 ++ U ++ W1 -> W = W1 ++ W2 ->
  exists P0 L0 C0 A0 o0, I P0 L0 C0 A0 o0 /\ PLCAeq2 P0 L0 C0 A0 o0 P L C A o.
Proof.
intros HI HE EF Ea1 Ha' Hm' Rm Ra RA RC Em' EWs.
destruct HE as (PmP & RL & _ & _ & Ro).
assert (WW := walk_W); rewrite EWs in WW; destruct (walk_app_inv _ _ _ _ WW) as [x [W1w W2w]].
assert (WU := walk_U).
assert (Em : m = U ++ W1 ++ W2) by (rewrite EWs; reflexivity).
assert (NLm : forall d, In d m -> fst d <> snd d) by (intros d Hd; exact (NL d (m_L d Hd))).
assert (InU : forall d, In d U -> In d m) by (intros d Hd; apply in_or_app; now left).
assert (InW1 : forall d, In d W1 -> In d m) by (intros d Hd; rewrite Em; apply in_or_app; right; apply in_or_app; now left).
assert (InW2 : forall d, In d W2 -> In d m) by (intros d Hd; rewrite Em; apply in_or_app; right; apply in_or_app; now right).
destruct (walk_trail x z W2 W2w (distinct_mid m (U ++ W1) W2 [] Dm ltac:(rewrite Em, app_nil_r, app_assoc; reflexivity)) (fun d H => NLm d (InW2 d H))) as [pxy T1].
destruct (walk_trail z y U WU (distinct_mid m [] U (W1 ++ W2) Dm Em) (fun d H => NLm d (InU d H))) as [pyz T2].
destruct (walk_trail y x W1 W1w (distinct_mid m U W1 W2 Dm Em) (fun d H => NLm d (InW1 d H))) as [pzx T3].
assert (H1 := Hn1 P L C r y z F U W n1 n2 D); assert (H2 := Hn2 P L C r y z F U W n1 n2 D).
assert (Len1 : 3 <= length (F ++ U)) by (destruct (circ_trail L C A o CT n1 H1) as [_ [_ [_ Le]]]; assert (E0 := Permutation_length (RotPerm _ _ (R1 P L C r y z F U W n1 n2 D))); unfold Circuit, Line, Point in *; lia).
assert (Len2 : 3 <= length (reverse_linelist F ++ W)) by (destruct (circ_trail L C A o CT n2 H2) as [_ [_ [_ Le]]]; assert (E0 := Permutation_length (RotPerm _ _ (R2 P L C r y z F U W n1 n2 D))); unfold Circuit, Line, Point in *; lia).
rewrite EF in Len1, Len2; simpl in Len1, Len2.
assert (C1 : 2 <= length U) by (unfold Line, Point in *; lia).
assert (C2' : 2 <= length (W2 ++ W1)) by (rewrite EWs in Len2; rewrite length_app in Len2 |- *; unfold Line, Point in *; lia).
assert (Nzy : z <> y) by (intro X; exact (NL (y, z) (FL' (y, z) ltac:(rewrite EF; now left)) (eq_sym X))).
assert (NL' : ~ LIn (z, y) L').
{ intro X; apply (listR_LIn _ _ _ RL) in X. apply L'_LIn in X; apply (proj2 X), In_LIn_rev; rewrite EF; now left. }
assert (Ha'' : In (W2 ++ U ++ W1) a') by (rewrite <- Em'; exact Hm').
assert (Y := add_inline P' L' C' A' o' a' x z y pxy pyz pzx W2 U W1 HI Ha' Ha'' T1 T2 T3 NL' Nzy C1 C2').
assert (Rnew1 : Rot ((y, z) :: U) n1).
{ apply Rot_sym; assert (R := R1 P L C r y z F U W n1 n2 D); rewrite EF in R; exact R. }
assert (Rnew2 : Rot (W2 ++ (z, y) :: W1) n2).
{ apply (Rot_trans _ (reverse_linelist F ++ W)); [| apply Rot_sym, (R2 P L C r y z F U W n1 n2 D)].
  rewrite EF, EWs. change (reverse_linelist [(y, z)]) with [(z, y)].
  change ([(z, y)] ++ W1 ++ W2) with ((z, y) :: W1 ++ W2). change ((z, y) :: W1 ++ W2) with (([(z, y)] ++ W1) ++ W2).
  exact (Rot_app W2 ([(z, y)] ++ W1)). }
eexists; eexists; eexists; eexists; eexists; split; [exact Y |].
rewrite <- Em'.
split; [| split; [| split; [| split]]].
- eapply Permutation_trans; [exact PmP |]. eapply Permutation_trans; [| apply Permutation_sym, perm_P].
  rewrite EF; reflexivity.
- apply (listR_perm_l _ (reverse_linelist F ++ L')).
  + apply (listR_perm_r _ _ (filter fF L ++ L2 L F)); [apply listR_app; [exact listR_rF | exact RL] | apply Permutation_sym, perm_L].
  + rewrite EF; reflexivity.
- eapply listR_perm_r; [| apply Permutation_sym; eapply Permutation_trans; [exact perm_C | apply perm_swap]].
  apply listR_cons; [exact Rnew1 | apply listR_cons; [exact Rnew2 | exact RC]].
- eapply listR_perm_r; [| apply Permutation_sym; eapply Permutation_trans; [exact perm_A | apply perm_swap]].
  rewrite Ea1 in Ra |- *. simpl in Ra. destruct (eq_listline_dec n1 n1) as [_ | X]; [| congruence].
  apply listR_cons; [apply listR_cons; [exact Rnew1 | apply listR_nil] |].
  apply listR_cons; [apply listR_cons; [exact Rnew2 | exact Ra] | rewrite <- Ea1; exact RA].
- exact Ro.
Qed.

End ReAdd.
