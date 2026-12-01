(** * 耳を外した地図

    耳 F（y から z への道）が、Circuit n1 の中に F ++ U の形で、Circuit n2 の中に (reverse_linelist F) ++ W の形で
    連続して現れ、F の途中の点に触れる Line が F のものだけのとき、
    F の Line と途中の点を外し、n1 と n2 を U ++ W につないだ地図は、連結なら [MapOK] を満たす（[ear_delete_ok]）。
    |P| は (|F| − 1)、|L| は |F|、|C| は 1 減るので、χ は変わらない。 *)

From Stdlib Require Import List Relations Lia Permutation Arith.
From PLCA Require Import EqIn Rotate PLCAobject PLCAvertex Graph MapEuler Split Ear Components.
Import ListNotations.

Local Notation ldec := (list_eq_dec eq_dline_dec).

Lemma in_rll (F : list Line) (d : Line) : In d (reverse_linelist F) <-> In (reverse d) F.
Proof.
unfold reverse_linelist; rewrite <- in_rev, in_map_iff; split.
- intros [f [<- Hf]]; rewrite reverse_reverse'; exact Hf.
- intro H; exists (reverse d); split; [apply reverse_reverse' | exact H].
Qed.

(** A ++ B を回した列の中で、A に入らない 2 つの続きは B の中の隣接 *)
Lemma cyc_app_B (A B : list Line) (u v : Line) :
  A <> [] -> cyc_next (A ++ B) u v -> ~ In u A -> ~ In v A -> adj B u v.
Proof.
intros NA H Nu Nv; apply cyc_next_app_inv in H.
destruct H as [[a [b E]] | [H | [[a [b [E1 E2]]] | [[a [b [E1 E2]]] | [[E _] | [E H]]]]]].
- exfalso; apply Nu; rewrite E; apply in_or_app; right; now left.
- exact H.
- exfalso; apply Nu; rewrite E1; apply in_or_app; right; now left.
- exfalso; apply Nv; rewrite E2; now left.
- contradiction.
- exfalso; apply (cyc_next_in _ _ _) in H; apply Nu, H.
Qed.

Lemma list_case {X : Type} (l : list X) : l = [] \/ exists a l', l = a :: l'.
Proof. destruct l as [| a l']; [now left | right; exists a, l'; reflexivity]. Qed.

Section EarDel.

Variables (P : list Point) (L : list Line) (C : list Circuit).
Variables (F U W : list Line) (n1 n2 : Circuit) (y z : Point).

Hypothesis M : PreMap P L C.
Hypothesis Hn1 : In n1 C.
Hypothesis Hn2 : In n2 C.
Hypothesis Ne : n1 <> n2.
Hypothesis R1 : Rot n1 (F ++ U).
Hypothesis R2 : Rot n2 (reverse_linelist F ++ W).
Hypothesis Wk : walk y F z.
Hypothesis Fne : F <> [].
Hypothesis NDF : NoDup (map fst F).
Local Notation I := (tl (map fst F)).
Hypothesis Iout : forall p, In p I -> forall l, In l L -> InPL p l -> LIn l F.
Hypothesis Nz : ~ In z I.
Hypothesis UWne : U ++ W <> [].

Local Notation rF := (reverse_linelist F).
Local Notation m := (U ++ W).

Definition P' : list Point := filter (fun p => if in_dec Nat.eq_dec p I then false else true) P.
Definition L' : list Line := filter (fun l => if LIn_dec l F then false else true) L.
Definition C' : list Circuit := m :: remove ldec n2 (remove ldec n1 C).

Lemma In_P' (p : Point) : In p P' <-> In p P /\ ~ In p I.
Proof. unfold P'; rewrite filter_In; destruct (in_dec Nat.eq_dec p I); intuition congruence. Qed.
Lemma In_L' (l : Line) : In l L' <-> In l L /\ ~ LIn l F.
Proof. unfold L'; rewrite filter_In; destruct (LIn_dec l F); intuition congruence. Qed.

Hypothesis Conn : gconnected P' L'.

(** *** 基本の事実 *)

Lemma ND1 : NoDup (F ++ U).
Proof. apply (Permutation_NoDup (RotPerm _ _ R1)), (pm_nodupc _ _ _ M n1 Hn1). Qed.
Lemma ND2 : NoDup (rF ++ W).
Proof. apply (Permutation_NoDup (RotPerm _ _ R2)), (pm_nodupc _ _ _ M n2 Hn2). Qed.

Lemma in_n1 (x : Line) : In x n1 <-> In x (F ++ U).
Proof. split; intro H; [apply (Permutation_in _ (RotPerm _ _ R1)) | apply (Permutation_in _ (Permutation_sym (RotPerm _ _ R1)))]; exact H. Qed.
Lemma in_n2 (x : Line) : In x n2 <-> In x (rF ++ W).
Proof. split; intro H; [apply (Permutation_in _ (RotPerm _ _ R2)) | apply (Permutation_in _ (Permutation_sym (RotPerm _ _ R2)))]; exact H. Qed.

Lemma cyc1 (u v : Line) : cyc_next (F ++ U) u v -> cyc_next n1 u v.
Proof. apply cyc_next_Rot, Rot_sym, R1. Qed.
Lemma cyc2 (u v : Line) : cyc_next (rF ++ W) u v -> cyc_next n2 u v.
Proof. apply cyc_next_Rot, Rot_sym, R2. Qed.

Lemma F_n1 (x : Line) : In x F -> In x n1.
Proof. intro H; apply in_n1, in_or_app; now left. Qed.
Lemma U_n1 (x : Line) : In x U -> In x n1.
Proof. intro H; apply in_n1, in_or_app; now right. Qed.
Lemma rF_n2 (x : Line) : In x rF -> In x n2.
Proof. intro H; apply in_n2, in_or_app; now left. Qed.
Lemma W_n2 (x : Line) : In x W -> In x n2.
Proof. intro H; apply in_n2, in_or_app; now right. Qed.

Lemma circ_of (x : Line) (c0 c : Circuit) : In c0 C -> In c C -> In x c0 -> In x c -> c0 = c.
Proof. intros H0 H Hx H1; exact (pm_uniq _ _ _ M c0 c x H0 H Hx H1). Qed.

Definition surv (d : Line) : Prop := ~ LIn d F.

Lemma U_surv (x : Line) : In x U -> surv x.
Proof.
intros H S; apply LIn_cases in S; destruct S as [S | S].
- exact (nodup_app_disj F U ND1 x S H).
- apply Ne, (circ_of x); [exact Hn1 | exact Hn2 | apply U_n1, H | apply rF_n2, in_rll, S].
Qed.

Lemma W_surv (x : Line) : In x W -> surv x.
Proof.
intros H S; apply LIn_cases in S; destruct S as [S | S].
- apply Ne, (circ_of x); [exact Hn1 | exact Hn2 | apply F_n1, S | apply W_n2, H].
- exact (nodup_app_disj rF W ND2 x (proj2 (in_rll F x) S) H).
Qed.

Lemma surv_rev (d : Line) : surv d -> surv (reverse d).
Proof. intros S H; apply S; rewrite <- (reverse_reverse' d); apply LIn_reverse, H. Qed.

Lemma rem_in_n12 (d : Line) : ~ surv d -> In d n1 \/ In d n2.
Proof.
intro S; destruct (LIn_dec d F) as [H | H]; [| contradiction].
apply LIn_cases in H; destruct H as [H | H]; [left; apply F_n1, H | right; apply rF_n2, in_rll, H].
Qed.

Lemma other_surv (c : Circuit) (d : Line) : In c C -> c <> n1 -> c <> n2 -> In d c -> surv d.
Proof.
intros Hc N1 N2 Hd S. destruct (rem_in_n12 d ltac:(intro X; exact (X S))) as [H | H].
- exact (N1 (circ_of d c n1 Hc Hn1 Hd H)).
- exact (N2 (circ_of d c n2 Hc Hn2 Hd H)).
Qed.

(** F の両端 *)
Lemma F_ends : exists f1 F1 F2 fm, F = f1 :: F1 /\ F = F2 ++ [fm] /\ fst f1 = y /\ snd fm = z.
Proof.
destruct F as [| f1 F1] eqn:EF; [exfalso; exact (Fne eq_refl) |].
destruct (@exists_last _ (f1 :: F1) ltac:(discriminate)) as [F2 [fm Em]].
exists f1, F1, F2, fm; repeat split; auto.
- exact (proj1 Wk).
- rewrite Em in Wk. destruct (walk_app_inv _ _ _ _ Wk) as [q [_ [_ E]]]; exact E.
Qed.

(** *** F の両端と U・W の両端 *)

Variables (f1 fm : Line) (F1 F2 : list Line).
Hypothesis EF1 : F = f1 :: F1.
Hypothesis EF2 : F = F2 ++ [fm].
Hypothesis Ey : fst f1 = y.
Hypothesis Ez : snd fm = z.

Lemma rF_first : exists R, rF = reverse fm :: R.
Proof. exists (reverse_linelist F2); rewrite EF2, reverse_linelist_snoc; reflexivity. Qed.
Lemma rF_last : rF = reverse_linelist F1 ++ [reverse f1].
Proof. rewrite EF1, reverse_linelist_cons; reflexivity. Qed.

Lemma closed1 (u v : Line) : cyc_next (F ++ U) u v -> snd u = fst v.
Proof. intro H; exact (pm_closed _ _ _ M n1 u v Hn1 (cyc1 u v H)). Qed.
Lemma closed2 (u v : Line) : cyc_next (rF ++ W) u v -> snd u = fst v.
Proof. intro H; exact (pm_closed _ _ _ M n2 u v Hn2 (cyc2 u v H)). Qed.

Lemma len_n1 : 2 <= length (F ++ U).
Proof. rewrite <- (Permutation_length (RotPerm _ _ R1)); exact (pm_len _ _ _ M n1 Hn1). Qed.
Lemma len_n2 : 2 <= length (rF ++ W).
Proof. assert (E := Permutation_length (RotPerm _ _ R2)); assert (H := pm_len _ _ _ M n2 Hn2); unfold Circuit, Line in *; lia. Qed.

(** U が空でなければ、先頭は z から、末尾は y へ *)
Lemma U_head (u : Line) (U' : list Line) : U = u :: U' -> fst u = z.
Proof.
intro EU; rewrite <- Ez; symmetry; apply closed1; rewrite EF2, EU, <- app_assoc; apply cyc_next_adj.
exists F2, U'; reflexivity.
Qed.
Lemma U_last (u : Line) (U' : list Line) : U = U' ++ [u] -> snd u = y.
Proof.
intro EU; rewrite <- Ey; apply closed1; rewrite EF1, EU; right; exists (F1 ++ U'); rewrite app_assoc; reflexivity.
Qed.
Lemma W_head (w : Line) (W' : list Line) : W = w :: W' -> fst w = y.
Proof.
intro EW; rewrite <- Ey; change (fst f1) with (snd (reverse f1)); symmetry; apply closed2.
rewrite rF_last, EW, <- app_assoc; apply cyc_next_adj; exists (reverse_linelist F1), W'; reflexivity.
Qed.
Lemma W_last (w : Line) (W' : list Line) : W = W' ++ [w] -> snd w = z.
Proof.
intro EW; destruct rF_first as [R ER]; rewrite <- Ez; change (snd fm) with (fst (reverse fm)); apply closed2.
rewrite ER, EW; right; exists (R ++ W'); rewrite app_assoc; reflexivity.
Qed.

(** U が空なら n1 は F だけ（y = z）、W が空なら n2 は rF だけ（y = z） *)
Lemma F1_ne_of_U (EU : U = []) : F1 <> [].
Proof. intro E; assert (Le := len_n1); rewrite EU, EF1, E in Le; simpl in Le; lia. Qed.

Lemma wrap_F (EU : U = []) : cyc_next (F ++ U) fm f1.
Proof.
rewrite EU, app_nil_r. assert (N1 := F1_ne_of_U EU).
destruct (@exists_last _ F1 N1) as [F3 [x E3]].
assert (Ex : x = fm) by (rewrite EF1, E3 in EF2; rewrite app_comm_cons in EF2; apply app_inj_tail in EF2; tauto).
right; exists F3; rewrite EF1, E3, Ex; reflexivity.
Qed.

Lemma yz_of_U (EU : U = []) : y = z.
Proof. rewrite <- Ey, <- Ez; symmetry; exact (closed1 fm f1 (wrap_F EU)). Qed.

Lemma rF_len_of_W (EW : W = []) : 2 <= length rF.
Proof. assert (Le := len_n2); rewrite EW, app_nil_r in Le; exact Le. Qed.

Lemma wrap_rF (EW : W = []) : cyc_next (rF ++ W) (reverse f1) (reverse fm).
Proof.
rewrite EW, app_nil_r. assert (Le := rF_len_of_W EW).
destruct rF_first as [R ER].
assert (RL := rF_last).
destruct (@exists_last _ R ltac:(intro E; rewrite ER, E in Le; simpl in Le; lia)) as [R' [x ER']].
assert (Ex : x = reverse f1) by (rewrite ER, ER', app_comm_cons in RL; apply app_inj_tail in RL; tauto).
right; exists R'; rewrite ER, ER', Ex; reflexivity.
Qed.

Lemma yz_of_W (EW : W = []) : y = z.
Proof.
assert (E := closed2 _ _ (wrap_rF EW)); rewrite <- Ey, <- Ez; destruct f1, fm; simpl in *; exact E.
Qed.

Lemma noloop_LIn' (x : Line) : LIn x L -> fst x <> snd x.
Proof.
intro H; apply LIn_cases in H; destruct H as [H | H]; [exact (pm_noloop _ _ _ M x H) |].
assert (N := pm_noloop _ _ _ M _ H); destruct x; unfold reverse in N; simpl in *; congruence.
Qed.

Lemma U_L (x : Line) : In x U -> LIn x L.
Proof. intro H; exact (pm_CL _ _ _ M n1 x Hn1 (U_n1 x H)). Qed.
Lemma W_L (x : Line) : In x W -> LIn x L.
Proof. intro H; exact (pm_CL _ _ _ M n2 x Hn2 (W_n2 x H)). Qed.

Lemma m_len2 : 2 <= length m.
Proof.
destruct (list_case U) as [EU | [u [U' EU]]].
- destruct (list_case W) as [EW | [w [W' EW]]]; [exfalso; apply UWne; rewrite EU, EW; reflexivity |].
  destruct (list_case W') as [EW' | [w' [W'' EW']]]; [| rewrite EU, EW, EW'; simpl; lia].
  exfalso; assert (Y := yz_of_U EU).
  apply (noloop_LIn' w (W_L w ltac:(rewrite EW; now left))).
  rewrite (W_head w [] ltac:(rewrite EW, EW'; reflexivity)), (W_last w [] ltac:(rewrite EW, EW'; reflexivity)); exact Y.
- destruct (list_case U') as [EU' | [u' [U'' EU']]]; [| rewrite EU, EU'; simpl; lia].
  destruct (list_case W) as [EW | [w [W' EW]]]; [| rewrite EU, EU', EW; simpl; lia].
  exfalso; assert (Y := yz_of_W EW).
  apply (noloop_LIn' u (U_L u ltac:(rewrite EU; now left))).
  rewrite (U_head u [] ltac:(rewrite EU, EU'; reflexivity)), (U_last u [] ltac:(rewrite EU, EU'; reflexivity)); symmetry; exact Y.
Qed.

(** *** 出口 *)

Definition ex1 : Line := match W with w :: _ => w | [] => match U with u :: _ => u | [] => (0, 0) end end.
Definition ex2 : Line := match U with u :: _ => u | [] => match W with w :: _ => w | [] => (0, 0) end end.

Local Notation N := (next_around C).
Local Notation N' := (next_around C').

Lemma in_C'_m : In m C'.
Proof. left; reflexivity. Qed.
Lemma in_C'_rest (c : Circuit) : In c C -> c <> n1 -> c <> n2 -> In c C'.
Proof. intros H N1 N2; right; apply in_in_remove; auto; apply in_in_remove; auto. Qed.
Lemma C'_cases (c : Circuit) : In c C' -> c = m \/ (In c C /\ c <> n1 /\ c <> n2).
Proof.
intros [E | H]; [left; congruence | right].
apply in_remove in H; destruct H as [H N2]; apply in_remove in H; tauto.
Qed.

Lemma surv_notF (x : Line) : surv x -> ~ In x F.
Proof. intros S H; apply S, In_LIn, H. Qed.
Lemma surv_notrF (x : Line) : surv x -> ~ In x rF.
Proof. intros S H; apply S, In_LIn_rev, in_rll, H. Qed.

Lemma S_same (x d : Line) : surv x -> surv d -> N x d -> N' x d.
Proof.
intros Sx Sd [c [Hc Hn]].
assert (Srx := surv_rev x Sx).
destruct (ldec c n1) as [-> | N1]; [| destruct (ldec c n2) as [-> | N2]].
- exists m; split; [exact in_C'_m |]. apply cyc_next_adj, adj_app_l.
  apply (cyc_app_B F U); [exact Fne | exact (cyc_next_Rot _ _ _ _ R1 Hn) | apply surv_notF, Srx | apply surv_notF, Sd].
- exists m; split; [exact in_C'_m |]. apply cyc_next_adj, adj_app_r.
  apply (cyc_app_B rF W); [| exact (cyc_next_Rot _ _ _ _ R2 Hn) | apply surv_notrF, Srx | apply surv_notrF, Sd].
  destruct rF_first as [R ER]; rewrite ER; discriminate.
- exists c; split; [apply in_C'_rest; auto | exact Hn].
Qed.

Lemma T1 (x : Line) : surv x -> N x f1 -> N' x ex1.
Proof.
intros Sx [c [Hc Hn]].
assert (f1n1 : In f1 n1) by (apply F_n1; rewrite EF1; now left).
assert (Ec : c = n1) by exact (circ_of f1 c n1 Hc Hn1 (proj2 (cyc_next_in _ _ _ Hn)) f1n1). subst c.
apply (cyc_next_Rot _ _ _ _ R1) in Hn.
destruct (@exists_last _ U) as [Ua [uk EU]].
{ intro EU. apply (surv_rev x Sx), In_LIn.
  rewrite (cyc_prev_functional _ _ _ _ ND1 Hn (wrap_F EU)), EF2; apply in_or_app; right; now left. }
assert (Ex : reverse x = uk).
{ apply (cyc_prev_functional _ _ _ _ ND1 Hn). rewrite EF1, EU; right; exists (F1 ++ Ua); rewrite app_assoc; reflexivity. }
exists m; split; [exact in_C'_m |]. rewrite Ex. unfold ex1.
assert (Le := m_len2).
destruct (list_case W) as [EW | [w [W' EW]]]; rewrite EW in Le |- *.
- rewrite app_nil_r in Le |- *. destruct Ua as [| u Ua'].
  + exfalso; rewrite EU in Le; simpl in Le; lia.
  + rewrite EU; simpl; right; exists Ua'; reflexivity.
- rewrite EU, <- app_assoc; apply cyc_next_adj; exists Ua, W'; reflexivity.
Qed.

Lemma T2 (x : Line) : surv x -> N x (reverse fm) -> N' x ex2.
Proof.
intros Sx [c [Hc Hn]].
destruct rF_first as [R ER].
assert (rn2 : In (reverse fm) n2) by (apply rF_n2; rewrite ER; now left).
assert (Ec : c = n2) by exact (circ_of _ c n2 Hc Hn2 (proj2 (cyc_next_in _ _ _ Hn)) rn2). subst c.
apply (cyc_next_Rot _ _ _ _ R2) in Hn.
destruct (@exists_last _ W) as [Wa [wk EW]].
{ intro EW. apply (surv_rev x Sx).
  rewrite (cyc_prev_functional _ _ _ _ ND2 Hn (wrap_rF EW)). apply In_LIn_rev; rewrite reverse_reverse', EF1; now left. }
assert (Ex : reverse x = wk).
{ apply (cyc_prev_functional _ _ _ _ ND2 Hn). rewrite ER, EW; right; exists (R ++ Wa); rewrite app_assoc; reflexivity. }
exists m; split; [exact in_C'_m |]. rewrite Ex. unfold ex2.
assert (Le := m_len2).
destruct (list_case U) as [EU | [u [U' EU]]]; rewrite EU in Le |- *.
- simpl in Le |- *. destruct Wa as [| w Wa'].
  + exfalso; rewrite EW in Le; simpl in Le; lia.
  + rewrite EW; simpl; right; exists Wa'; reflexivity.
- rewrite EW; simpl; right; exists (U' ++ Wa); rewrite app_assoc; reflexivity.
Qed.

Lemma D1 (d : Line) : N f1 d -> (d = ex1 /\ surv d) \/ (d = reverse fm /\ ex1 = ex2).
Proof.
intros [c [Hc Hn]].
assert (rn2 : In (reverse f1) n2) by (apply rF_n2; rewrite rF_last; apply in_or_app; right; now left).
assert (Ec : c = n2) by exact (circ_of _ c n2 Hc Hn2 (proj1 (cyc_next_in _ _ _ Hn)) rn2). subst c.
apply (cyc_next_Rot _ _ _ _ R2) in Hn.
unfold ex1, ex2; destruct (list_case W) as [EW | [w [W' EW]]].
- right; split; [exact (cyc_next_functional _ _ _ _ ND2 Hn (wrap_rF EW)) |].
  rewrite EW; destruct (list_case U) as [EU | [u [U' EU]]]; [exfalso; apply UWne; rewrite EU, EW; reflexivity | rewrite EU; reflexivity].
- left. assert (E : d = w).
  { apply (cyc_next_functional _ _ _ _ ND2 Hn). rewrite rF_last, EW, <- app_assoc; apply cyc_next_adj.
    exists (reverse_linelist F1), W'; reflexivity. }
  rewrite EW; split; [exact E | rewrite E; apply W_surv; rewrite EW; now left].
Qed.

Lemma D2 (d : Line) : N (reverse fm) d -> (d = ex2 /\ surv d) \/ (d = f1 /\ ex2 = ex1).
Proof.
intros [c [Hc Hn]]. rewrite reverse_reverse' in Hn.
assert (fn1 : In fm n1) by (apply F_n1; rewrite EF2; apply in_or_app; right; now left).
assert (Ec : c = n1) by exact (circ_of _ c n1 Hc Hn1 (proj1 (cyc_next_in _ _ _ Hn)) fn1). subst c.
apply (cyc_next_Rot _ _ _ _ R1) in Hn.
unfold ex1, ex2; destruct (list_case U) as [EU | [u [U' EU]]].
- right; split; [exact (cyc_next_functional _ _ _ _ ND1 Hn (wrap_F EU)) |].
  rewrite EU; destruct (list_case W) as [EW | [w [W' EW]]]; [exfalso; apply UWne; rewrite EU, EW; reflexivity | rewrite EW; reflexivity].
- left. assert (E : d = u).
  { apply (cyc_next_functional _ _ _ _ ND1 Hn). rewrite EF2, EU, <- app_assoc; apply cyc_next_adj.
    exists F2, U'; reflexivity. }
  rewrite EU; split; [exact E | rewrite E; apply U_surv; rewrite EU; now left].
Qed.

(** 外される向きつき Line のうち、途中の点以外から出るのは f1 と reverse fm だけ *)
Lemma NoDup_map_inj_in {X Y : Type} (f : X -> Y) (K : list X) (a b : X) :
  NoDup (map f K) -> In a K -> In b K -> f a = f b -> a = b.
Proof.
induction K as [| c K IH]; intros N Ha Hb E; [destruct Ha |].
simpl in N; apply NoDup_cons_iff in N; destruct N as [Nc N].
destruct Ha as [<- | Ha], Hb as [<- | Hb]; auto.
- exfalso; apply Nc; rewrite E; apply in_map, Hb.
- exfalso; apply Nc; rewrite <- E; apply in_map, Ha.
Qed.

Lemma snd_in_I (f : Line) : In f F -> f <> fm -> In (snd f) I.
Proof.
intros Hf Nf; destruct (in_split _ _ Hf) as [A [B EA]].
destruct B as [| f' B].
- exfalso; apply Nf; rewrite EF2 in EA; apply app_inj_tail in EA; destruct EA; congruence.
- assert (W' := Wk); rewrite EA in W'. destruct (walk_app_inv _ _ _ _ W') as [q [_ [_ [E _]]]].
  rewrite <- E. rewrite EA. destruct A as [| a A]; simpl; [now left |].
  rewrite map_app; apply in_or_app; right; simpl; right; now left.
Qed.

Lemma rem_at (d : Line) : ~ surv d -> ~ In (fst d) I -> d = f1 \/ d = reverse fm.
Proof.
intros S NI; destruct (LIn_dec d F) as [H | H]; [| contradiction].
apply LIn_cases in H; destruct H as [H | H].
- left; apply (NoDup_map_inj_in fst F d f1 NDF H); [rewrite EF1; now left |].
  assert (Hm : In (fst d) (map fst F)) by (apply in_map, H).
  rewrite EF1 in Hm; simpl in Hm; destruct Hm as [E | Hm]; [symmetry; exact E |].
  exfalso; apply NI; rewrite EF1; exact Hm.
- right. destruct (eq_dline_dec (reverse d) fm) as [E | Nf]; [rewrite <- E, reverse_reverse'; reflexivity |].
  exfalso; apply NI; assert (S' := snd_in_I _ H Nf); destruct d; exact S'.
Qed.

Lemma N_fst (a d : Line) : N a d -> fst d = fst a.
Proof. intros [c [Hc Hn]]; symmetry; assert (E := pm_closed _ _ _ M c _ _ Hc Hn); destruct a; exact E. Qed.

Lemma reach_transfer (a b : Line) :
  clos_refl_trans_1n Line N a b -> ~ In (fst a) I -> surv b ->
  (surv a -> clos_refl_trans Line N' a b) /\
  (a = f1 -> clos_refl_trans Line N' ex1 b) /\ (a = reverse fm -> clos_refl_trans Line N' ex2 b).
Proof.
induction 1 as [a | a d b Had R IH]; intros NI Sb.
- repeat split; intros; [apply rt_refl | subst; exfalso; apply Sb, In_LIn; rewrite EF1; now left |].
  subst; exfalso; apply Sb, In_LIn_rev; rewrite reverse_reverse', EF2; apply in_or_app; right; now left.
- assert (NId : ~ In (fst d) I) by (rewrite (N_fst a d Had); exact NI).
  destruct (IH NId Sb) as [IH1 [IH2 IH3]].
  repeat split.
  + intro Sa. destruct (LIn_dec d F) as [Rd | Sd].
    * destruct (rem_at d ltac:(intro X; exact (X Rd)) NId) as [-> | ->].
      -- eapply rt_trans; [apply rt_step, (T1 a Sa Had) | apply IH2; reflexivity].
      -- eapply rt_trans; [apply rt_step, (T2 a Sa Had) | apply IH3; reflexivity].
    * eapply rt_trans; [apply rt_step, (S_same a d Sa Sd Had) | apply IH1, Sd].
  + intro E; subst a. destruct (D1 d Had) as [[-> Sd] | [-> E]]; [apply IH1, Sd | rewrite E; apply IH3; reflexivity].
  + intro E; subst a. destruct (D2 d Had) as [[-> Sd] | [-> E]]; [apply IH1, Sd | rewrite E; apply IH2; reflexivity].
Qed.

(** *** 新しい地図が MapOK を満たす *)

Lemma Surv' (x : Line) : LIn x L -> surv x -> LIn x L'.
Proof.
intros H S; apply LIn_cases in H; destruct H as [H | H].
- apply In_LIn, In_L'; split; [exact H | exact S].
- apply In_LIn_rev, In_L'; split; [exact H | exact (surv_rev x S)].
Qed.

Lemma L'_LIn (x : Line) : LIn x L' -> LIn x L /\ surv x.
Proof.
intro H; apply LIn_cases in H; destruct H as [H | H]; apply In_L' in H; destruct H as [H S].
- split; [apply In_LIn, H | exact S].
- split; [apply In_LIn_rev, H |]. intro X; apply S, LIn_reverse, X.
Qed.

Lemma LP' (p : Point) (x : Line) : In x L' -> InPL p x -> In p P'.
Proof.
intros Hx Hp; apply In_L' in Hx; destruct Hx as [Hx S]; apply In_P'; split; [exact (pm_LP _ _ _ M p x Hx Hp) |].
intro HI; exact (S (Iout p HI x Hx Hp)).
Qed.

Lemma LIn_LP' (p : Point) (x : Line) : LIn x L' -> InPL p x -> In p P'.
Proof.
intros H Hp; apply LIn_cases in H; destruct H as [H | H]; [exact (LP' p x H Hp) |].
apply (LP' p _ H); destruct x; unfold InPL, reverse in *; simpl in *; tauto.
Qed.

Lemma m_L' (x : Line) : In x m -> LIn x L'.
Proof.
intro H; apply in_app_or in H; destruct H as [H | H].
- apply Surv'; [apply U_L, H | apply U_surv, H].
- apply Surv'; [apply W_L, H | apply W_surv, H].
Qed.

Lemma yz_on_m (p : Point) : p = y \/ p = z -> exists d, In d m /\ InPL p d.
Proof.
intro Pyz.
destruct (list_case U) as [EU | [u [U' EU]]]; destruct (list_case W) as [EW | [w [W' EW]]].
  - exfalso; apply UWne; rewrite EU, EW; reflexivity.
  - destruct (@exists_last _ W ltac:(rewrite EW; discriminate)) as [Wa [wk EWk]].
    destruct Pyz as [-> | ->]; [exists w; split; [apply in_or_app; right; rewrite EW; now left | left; exact (W_head w W' EW)] |].
    exists wk; split; [apply in_or_app; right; rewrite EWk; apply in_or_app; right; now left | right; exact (W_last wk Wa EWk)].
  - destruct (@exists_last _ U ltac:(rewrite EU; discriminate)) as [Ua [uk EUk]].
    destruct Pyz as [-> | ->]; [exists uk; split; [apply in_or_app; left; rewrite EUk; apply in_or_app; right; now left | right; exact (U_last uk Ua EUk)] |].
    exists u; split; [apply in_or_app; left; rewrite EU; now left | left; exact (U_head u U' EU)].
  - destruct (@exists_last _ U ltac:(rewrite EU; discriminate)) as [Ua [uk EUk]].
    destruct Pyz as [-> | ->]; [exists uk; split; [apply in_or_app; left; rewrite EUk; apply in_or_app; right; now left | right; exact (U_last uk Ua EUk)] |].
    exists u; split; [apply in_or_app; left; rewrite EU; now left | left; exact (U_head u U' EU)].
Qed.

Theorem ear_delete_pre : PreMap P' L' C'.
Proof.
assert (NDU : NoDup U) by exact (nodup_app_r _ _ ND1).
assert (NDW : NoDup W) by exact (nodup_app_r _ _ ND2).
assert (Disj : forall x, In x U -> ~ In x W) by (intros x H1 H2; exact (Ne (circ_of x n1 n2 Hn1 Hn2 (U_n1 x H1) (W_n2 x H2)))).
assert (m_n12 : forall x, In x m -> In x n1 \/ In x n2)
  by (intros x H; apply in_app_or in H; destruct H; [left; apply U_n1 | right; apply W_n2]; assumption).
constructor.
- exact LP'.
- intros p Hp; apply In_P' in Hp; destruct Hp as [Hp NI].
  destruct (pm_PL _ _ _ M p Hp) as [l [Hl Hpl]].
  destruct (LIn_dec l F) as [HF | HF]; [| exists l; split; [apply In_L'; split; assumption | exact Hpl]].
  assert (Pyz : p = y \/ p = z).
  { apply LIn_cases in HF.
    assert (Ex : exists f, In f F /\ (p = fst f \/ p = snd f)).
    { destruct HF as [X | X]; [exists l; split; [exact X | destruct Hpl; [left | right]; congruence] |].
      exists (reverse l); split; [exact X | destruct l; unfold InPL, reverse in *; simpl in *; destruct Hpl; [right | left]; congruence]. }
    destruct Ex as [f [Hf [-> | ->]]].
    - assert (Hm : In (fst f) (map fst F)) by (apply in_map, Hf).
      rewrite EF1 in Hm; simpl in Hm; destruct Hm as [E | Hm]; [left; rewrite <- E; exact Ey | exfalso; apply NI; rewrite EF1; exact Hm].
    - destruct (eq_dline_dec f fm) as [-> | Nf]; [right; exact Ez | exfalso; exact (NI (snd_in_I f Hf Nf))]. }
  assert (Ex := yz_on_m p Pyz).
  destruct Ex as [d [Hd Hpd]].
  destruct (LIn_cases _ _ (m_L' d Hd)) as [X | X]; [exists d; split; assumption |].
  exists (reverse d); split; [exact X | destruct d; unfold InPL, reverse in *; simpl in *; tauto].
- intros d Hd; destruct (L'_LIn d Hd) as [HdL Sd].
  destruct (pm_dart _ _ _ M d HdL) as [c [Hc Hdc]].
  destruct (ldec c n1) as [-> | N1]; [| destruct (ldec c n2) as [-> | N2]].
  + apply in_n1, in_app_or in Hdc; destruct Hdc as [H | H]; [exfalso; exact (surv_notF d Sd H) |].
    exists m; split; [exact in_C'_m | apply in_or_app; now left].
  + apply in_n2, in_app_or in Hdc; destruct Hdc as [H | H]; [exfalso; exact (surv_notrF d Sd H) |].
    exists m; split; [exact in_C'_m | apply in_or_app; now right].
  + exists c; split; [apply in_C'_rest; auto | exact Hdc].
- intros c d Hc Hd; destruct (C'_cases c Hc) as [-> | [HcC [N1 N2]]]; [exact (m_L' d Hd) |].
  apply Surv'; [exact (pm_CL _ _ _ M c d HcC Hd) | exact (other_surv c d HcC N1 N2 Hd)].
- intros c c' d Hc Hc' Hd Hd'.
  destruct (C'_cases c Hc) as [-> | [HcC [N1 N2]]], (C'_cases c' Hc') as [-> | [HcC' [N1' N2']]]; auto.
  + exfalso; destruct (m_n12 d Hd) as [H | H].
    * exact (N1' (circ_of d c' n1 HcC' Hn1 Hd' H)).
    * exact (N2' (circ_of d c' n2 HcC' Hn2 Hd' H)).
  + exfalso; destruct (m_n12 d Hd') as [H | H].
    * exact (N1 (circ_of d c n1 HcC Hn1 Hd H)).
    * exact (N2 (circ_of d c n2 HcC Hn2 Hd H)).
  + exact (pm_uniq _ _ _ M c c' d HcC HcC' Hd Hd').
- intros c Hc; destruct (C'_cases c Hc) as [-> | [HcC _]]; [| exact (pm_nodupc _ _ _ M c HcC)].
  apply NoDup_app'; assumption.
- intros c Hc; destruct (C'_cases c Hc) as [-> | [HcC _]]; [exact m_len2 | exact (pm_len _ _ _ M c HcC)].
- intros c d d' Hc Hn; destruct (C'_cases c Hc) as [-> | [HcC _]]; [| exact (pm_closed _ _ _ M c d d' HcC Hn)].
  apply cyc_next_app_inv in Hn.
  destruct Hn as [H | [H | [[a [b [Ea Eb]]] | [[a [b [Ea Eb]]] | [[EU H] | [EW H]]]]]].
  + apply closed1, cyc_next_adj, adj_app_r, H.
  + apply closed2, cyc_next_adj, adj_app_r, H.
  + rewrite (U_last d a Ea), (W_head d' b Eb); reflexivity.
  + rewrite (W_last d a Ea), (U_head d' b Eb); reflexivity.
  + destruct H as [A | [l0 E0]]; [apply closed2, cyc_next_adj, adj_app_r, A |].
    rewrite (W_last d (d' :: l0) ltac:(rewrite E0; reflexivity)), (W_head d' (l0 ++ [d]) E0); symmetry; exact (yz_of_U EU).
  + destruct H as [A | [l0 E0]]; [apply closed1, cyc_next_adj, adj_app_r, A |].
    rewrite (U_last d (d' :: l0) ltac:(rewrite E0; reflexivity)), (U_head d' (l0 ++ [d]) E0); exact (yz_of_W EW).
- apply NoDup_filter, (pm_NoDupP _ _ _ M).
- apply NoDup_filter, (pm_NoDupL _ _ _ M).
- intros x x' Hx Hx' E; apply In_L' in Hx, Hx'; apply (pm_ulL _ _ _ M); tauto.
- constructor.
  + intro H; apply in_remove in H; destruct H as [H N2]; apply in_remove in H; destruct H as [H N1].
    destruct m as [| d0 m'] eqn:Em; [exact (UWne eq_refl) |].
    destruct (m_n12 d0 ltac:(now left)) as [I1 | I2].
    * exact (N1 (circ_of d0 _ n1 H Hn1 ltac:(now left) I1)).
    * exact (N2 (circ_of d0 _ n2 H Hn2 ltac:(now left) I2)).
  + apply NoDup_remove_gen, NoDup_remove_gen, (pm_NoDupC _ _ _ M).
- intros x Hx; apply In_L' in Hx; exact (pm_noloop _ _ _ M x (proj1 Hx)).
- intros p d d' Hp [Ed Hd] [Ed' Hd'].
  apply In_P' in Hp; destruct (L'_LIn d Hd) as [HdL Sd], (L'_LIn d' Hd') as [HdL' Sd'].
  assert (R := pm_vertex _ _ _ M p d d' (proj1 Hp) (conj Ed HdL) (conj Ed' HdL')).
  apply clos_rt_rt1n in R.
  exact (proj1 (reach_transfer d d' R ltac:(rewrite Ed; exact (proj2 Hp)) Sd') Sd).
Qed.

Theorem ear_delete_ok : MapOK P' L' C'.
Proof. exact (map_of_pre _ _ _ ear_delete_pre Conn). Qed.

(** *** 長さ：χ は変わらない *)

Hypothesis UD : forall A B d x, F = A ++ d :: B -> In x (A ++ B) -> ~ eq_ul x d.

Lemma length_filter_neg {X : Type} (f : X -> bool) (l : list X) :
  length (filter f l) + length (filter (fun x => negb (f x)) l) = length l.
Proof. induction l as [| a l IH]; simpl; [reflexivity |]; destruct (f a); simpl; lia. Qed.

Lemma I_in_P (p : Point) : In p I -> In p P.
Proof.
intro H; rewrite EF1 in H; simpl in H; apply in_map_iff in H; destruct H as [f [<- Hf]].
assert (HL : LIn f L) by (apply (pm_CL _ _ _ M n1 f Hn1), F_n1; rewrite EF1; now right).
apply LIn_cases in HL; destruct HL as [H | H]; [apply (pm_LP _ _ _ M _ f H); left; reflexivity |].
apply (pm_LP _ _ _ M _ _ H); destruct f; unfold InPL, reverse; simpl; tauto.
Qed.

Lemma length_P' : length P' + length I = length P.
Proof.
assert (E := length_filter_neg (fun p => if in_dec Nat.eq_dec p I then true else false) P).
assert (NDI : NoDup I) by (rewrite EF1 in NDF; simpl in NDF; apply NoDup_cons_iff in NDF; rewrite EF1; exact (proj2 NDF)).
assert (Pm : Permutation (filter (fun p => if in_dec Nat.eq_dec p I then true else false) P) I).
{ apply NoDup_Permutation; [apply NoDup_filter, (pm_NoDupP _ _ _ M) | exact NDI |].
  intro p; rewrite filter_In; destruct (in_dec Nat.eq_dec p I); split; try tauto; [intro H; split; [apply I_in_P, H | reflexivity] | intros [_ D]; discriminate]. }
rewrite (Permutation_length Pm) in E. unfold P'.
replace (filter (fun p => if in_dec Nat.eq_dec p I then false else true) P)
  with (filter (fun x => negb (if in_dec Nat.eq_dec x I then true else false)) P)
  by (apply filter_ext; intro p; destruct (in_dec Nat.eq_dec p I); reflexivity).
unfold Point in *; lia.
Qed.

Definition gL (f : Line) : Line := if in_dec eq_dline_dec f L then f else reverse f.

Lemma gL_ul (f : Line) : eq_ul (gL f) f.
Proof. unfold gL; destruct (in_dec eq_dline_dec f L); [constructor | constructor 2; apply reverse_reverse']. Qed.

Lemma F_L (f : Line) : In f F -> LIn f L.
Proof. intro H; exact (pm_CL _ _ _ M n1 f Hn1 (F_n1 f H)). Qed.

Lemma gL_in (f : Line) : In f F -> In (gL f) L.
Proof.
intro H; unfold gL; destruct (in_dec eq_dline_dec f L) as [Y | N]; [exact Y |].
destruct (LIn_cases _ _ (F_L f H)); [contradiction | assumption].
Qed.

Lemma nodup_map_gL : forall F0, (forall A B d x, F0 = A ++ d :: B -> In x (A ++ B) -> ~ eq_ul x d) -> NoDup (map gL F0).
Proof.
induction F0 as [| d B IH]; intro U0; simpl; constructor.
- intro H; apply in_map_iff in H; destruct H as [x [Ex Hx]].
  apply (U0 [] B d x eq_refl Hx).
  apply (eq_ul_trans _ _ _ (eq_ul_sym _ _ (gL_ul x))); rewrite Ex; apply gL_ul.
- apply IH; intros A B' d' x E Hx; apply (U0 (d :: A) B' d' x); [rewrite E; reflexivity | simpl; now right].
Qed.

Lemma length_L' : length L' + length F = length L.
Proof.
assert (E := length_filter_neg (fun l => if LIn_dec l F then true else false) L).
assert (Pm : Permutation (filter (fun l => if LIn_dec l F then true else false) L) (map gL F)).
{ apply NoDup_Permutation; [apply NoDup_filter, (pm_NoDupL _ _ _ M) | apply nodup_map_gL, UD |].
  intro l; rewrite filter_In, in_map_iff; split.
  - intros [Hl D]; destruct (LIn_dec l F) as [HF | _]; [| discriminate].
    apply LIn_cases in HF; destruct HF as [HF | HF].
    + exists l; split; [| exact HF]. unfold gL; destruct (in_dec eq_dline_dec l L); [reflexivity | contradiction].
    + exists (reverse l); split; [| exact HF]. unfold gL; destruct (in_dec eq_dline_dec (reverse l) L) as [Y | N].
      * apply (pm_ulL _ _ _ M _ _ Y Hl); constructor 2; apply reverse_reverse'.
      * apply reverse_reverse'.
  - intros [f [<- Hf]]; split; [exact (gL_in f Hf) |].
    destruct (LIn_dec (gL f) F) as [_ | N]; [reflexivity | exfalso; apply N].
    apply (In_LIn_eq_ul (gL f) f F Hf (gL_ul f)). }
rewrite (Permutation_length Pm), length_map in E. unfold L'.
replace (filter (fun l => if LIn_dec l F then false else true) L)
  with (filter (fun x => negb (if LIn_dec x F then true else false)) L)
  by (apply filter_ext; intro l; destruct (LIn_dec l F); reflexivity).
unfold Line, Point in *; lia.
Qed.

Lemma length_C' : S (length C') = length C.
Proof.
unfold C'; cbn [length].
assert (E1 := remove_length_in ldec n1 C (pm_NoDupC _ _ _ M) Hn1).
assert (E2 := remove_length_in ldec n2 (remove ldec n1 C) (NoDup_remove_gen _ _ _ (pm_NoDupC _ _ _ M))
                 (in_in_remove _ _ (not_eq_sym Ne) Hn2)).
unfold Circuit, Line in *; lia.
Qed.

Theorem ear_delete_sphere : length P + length C = length L + 2 -> length P' + length C' = length L' + 2.
Proof.
intro Eu. assert (E1 := length_P'); assert (E2 := length_L'); assert (E3 := length_C').
assert (EI : S (length I) = length F) by (rewrite EF1; simpl; rewrite length_map; reflexivity).
unfold Circuit, Line, Point in *; lia.
Qed.

End EarDel.
