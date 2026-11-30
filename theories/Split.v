(** * 球面では、両側が同じ Circuit の Line は橋

    Circuit c の中に l と reverse l の両方があるとき、c は l X1 (reverse l) X2 の形をしている。
    l を外してもグラフが連結なら、X1 と X2 は空でなく、c を X1 と X2 の 2 つに分けた地図が [MapOK] を満たす。
    すると |C| が 1 増えて |L| が 1 減るので、|P| + |C| = |L| + 2（球面）なら [map_euler] に反する。 *)

From Stdlib Require Import List Relations Lia Permutation Arith.
From PLCA Require Import Rotate PLCAobject PLCAvertex Graph MapEuler.
Import ListNotations.

Lemma nodup_app_disj {X : Type} (a b : list X) : NoDup (a ++ b) -> forall x, In x a -> ~ In x b.
Proof.
induction a as [| y a IH]; intros N x H1 H2; [destruct H1 |].
simpl in N; apply NoDup_cons_iff in N; destruct N as [Ha Hb].
destruct H1 as [<- | H1]; [apply Ha, in_or_app; now right | exact (IH Hb x H1 H2)].
Qed.

Lemma parts_adj (X Y : list Line) (r u v : Line) (a b : list Line) :
  X ++ r :: Y = a ++ u :: v :: b -> u <> r -> v <> r -> adj X u v \/ adj Y u v.
Proof.
intros E N2 N4; revert a E; induction X as [| x X IH]; intros a E; simpl in E.
- destruct a as [| a1 a]; simpl in E; injection E as E1 E; [congruence |].
  right; exists a, b; exact E.
- destruct a as [| a1 a]; simpl in E; injection E as E1 E.
  + destruct X as [| x' X]; simpl in E; injection E as E2 E; [congruence |].
    left; exists [], X; subst; reflexivity.
  + destruct (IH a E) as [[a' [b' E']] | H]; [left; exists (x :: a'), b'; rewrite E'; reflexivity | right; exact H].
Qed.

Local Notation ldec := (list_eq_dec eq_dline_dec).

Section Split.

Variables (P : list Point) (L : list Line) (C : list Circuit).
Variables (c : Circuit) (l : Line) (X1 X2 : list Line).

Hypothesis M : MapOK P L C.
Hypothesis Hl : LIn l L.
Hypothesis Hc : In c C.
Hypothesis Rc : Rot c (l :: X1 ++ reverse l :: X2).

Local Notation r := (reverse l).
Local Notation cc := (l :: X1 ++ r :: X2).

(** l と r を除いた Line の列（どの順で除いても使えるように、満たすべき性質で書く） *)
Variable Ls : list Line.
Hypothesis Ls_spec : forall x, In x Ls <-> In x L /\ x <> l /\ x <> r.

Lemma NDc : NoDup cc.
Proof. apply (Permutation_NoDup (RotPerm _ _ Rc)), (mo_nodupc _ _ _ M c Hc). Qed.

Lemma In_c (x : Line) : In x c <-> In x cc.
Proof. split; intro H; [apply (Permutation_in _ (RotPerm _ _ Rc)) | apply (Permutation_in _ (Permutation_sym (RotPerm _ _ Rc)))]; exact H. Qed.

Lemma cycc (u v : Line) : cyc_next cc u v -> cyc_next c u v.
Proof. apply cyc_next_Rot, Rot_sym, Rc. Qed.

Lemma noloop_LIn (x : Line) : LIn x L -> fst x <> snd x.
Proof.
intro H; apply LIn_cases in H; destruct H as [H | H]; [exact (mo_noloop _ _ _ M x H) |].
assert (N := mo_noloop _ _ _ M _ H); destruct x; unfold reverse in N; simpl in *; congruence.
Qed.

Lemma r_neq_l : r <> l.
Proof. apply reverse_neq, noloop_LIn, Hl. Qed.

Lemma l_in_c : In l c.
Proof. apply In_c; now left. Qed.
Lemma r_in_c : In r c.
Proof. apply In_c; right; apply in_or_app; right; now left. Qed.

Lemma ND_parts : ~ In l X1 /\ ~ In l X2 /\ ~ In r X1 /\ ~ In r X2 /\ (forall x, In x X1 -> ~ In x X2).
Proof.
assert (N := NDc); inversion N as [| a b Hl0 N1]; subst.
apply NoDup_remove in N1; destruct N1 as [N2 Hr0].
repeat split.
- intro H; apply Hl0, in_or_app; now left.
- intro H; apply Hl0, in_or_app; right; now right.
- intro H; apply Hr0, in_or_app; now left.
- intro H; apply Hr0, in_or_app; now right.
- exact (nodup_app_disj X1 X2 N2).
Qed.

Lemma circ_of (x : Line) (c0 : Circuit) : In c0 C -> In x c0 -> In x c -> c0 = c.
Proof. intros H0 Hx H1; exact (mo_uniq _ _ _ M c0 c x H0 Hc Hx H1). Qed.

(** Ls の Line *)
Lemma Ls_sub (x : Line) : LIn x Ls -> LIn x L.
Proof. intro H; apply LIn_cases in H; apply LIn_iff'; destruct H as [H | H]; apply Ls_spec in H; tauto. Qed.

Lemma Ls_not_lr (x : Line) : LIn x Ls -> x <> l /\ x <> r.
Proof.
intro H; apply LIn_cases in H; destruct H as [H | H]; apply Ls_spec in H; [tauto |].
destruct H as [_ [N1 N2]]; split; intro E; subst x; [apply N2; reflexivity | apply N1; apply reverse_reverse'].
Qed.

Lemma Surv (x : Line) : LIn x L -> x <> l -> x <> r -> LIn x Ls.
Proof.
intros H N1 N2; apply LIn_cases in H; apply LIn_iff'; destruct H as [H | H]; [left | right]; apply Ls_spec; repeat split; auto.
- intro E; apply N2; rewrite <- E, reverse_reverse'; reflexivity.
- intro E; apply N1; destruct x, l; unfold reverse in *; simpl in *; congruence.
Qed.

Lemma Surv_parts (x : Line) : In x X1 \/ In x X2 -> LIn x Ls.
Proof.
destruct ND_parts as (A1 & A2 & A3 & A4 & _).
intro H; apply Surv.
- apply (mo_CL _ _ _ M c x Hc), In_c; right; apply in_or_app; destruct H; [now left | right; now right].
- intro E; subst; tauto.
- intro E; rewrite E in H; tauto.
Qed.

(** ** X1 が空なら、l の終点から出る Line は r だけで、連結性に反する *)

Lemma X1_nonempty : gconnected P Ls -> X1 <> [].
Proof.
intros Conn E1.
set (q := snd l).
assert (Nr : forall z, next_around C r z -> z = r).
{ intros z [c0 [H0 Hn]]. rewrite reverse_reverse' in Hn.
  assert (E0 : c0 = c) by exact (circ_of l c0 H0 (proj1 (cyc_next_in _ _ _ Hn)) l_in_c). subst c0.
  apply (cyc_next_functional cc l); [exact NDc | exact (cyc_next_Rot _ _ _ _ Rc Hn) |].
  rewrite E1; apply cyc_next_adj; exists [], X2; reflexivity. }
assert (Only : forall x d, clos_refl_trans_1n Line (next_around C) x d -> x = r -> d = r).
{ clear - Nr. intros x d R; induction R as [| x z y S R IH]; intro Ex; [exact Ex |].
  apply IH. subst x. exact (Nr z S). }
assert (Hq : In q P).
{ destruct (LIn_cases _ _ Hl) as [H | H]; [apply (mo_LP _ _ _ M q l H); right; reflexivity |].
  apply (mo_LP _ _ _ M q r H); left; reflexivity. }
assert (Hp : In (fst l) P).
{ destruct (LIn_cases _ _ Hl) as [H | H]; [apply (mo_LP _ _ _ M _ l H); left; reflexivity |].
  apply (mo_LP _ _ _ M _ r H); right; reflexivity. }
assert (G := Conn q (fst l) Hq Hp).
inversion G as [q0 Eq H | q0 q' z He G' Eq1 Eq2]; [exact (noloop_LIn l Hl (eq_sym H)) |].
subst q0 z.
set (d := (q, q')).
assert (HdLs : LIn d Ls) by (destruct He as [H | H]; [apply In_LIn, H | apply In_LIn_rev, H]).
assert (Rd := mo_vertex _ _ _ M q r d Hq (conj eq_refl (LIn_reverse _ _ Hl)) (conj eq_refl (Ls_sub d HdLs))).
apply clos_rt_rt1n in Rd; assert (Ed := Only _ _ Rd eq_refl).
exact (proj2 (Ls_not_lr d HdLs) Ed).
Qed.

(** ** 面を X1 と X2 に分けた地図 *)

Hypothesis Ls_nd : NoDup Ls.
Hypothesis NE1 : X1 <> [].
Hypothesis NE2 : X2 <> [].
Hypothesis Conn : gconnected P Ls.

Definition Cs : list Circuit := X1 :: X2 :: remove ldec c C.

Lemma adj_X1 (u v : Line) : adj X1 u v -> cyc_next cc u v.
Proof. intros [a [b E]]; apply cyc_next_adj; exists (l :: a), (b ++ r :: X2); rewrite E; simpl; try rewrite <- app_assoc; reflexivity. Qed.
Lemma adj_X2 (u v : Line) : adj X2 u v -> cyc_next cc u v.
Proof. intros [a [b E]]; apply cyc_next_adj; exists (l :: X1 ++ r :: a), b; rewrite E; simpl; try rewrite <- app_assoc; reflexivity. Qed.

Lemma X1_ends : exists h1 X1a X1b t1, X1 = h1 :: X1a /\ X1 = X1b ++ [t1] /\ snd l = fst h1 /\ snd t1 = fst r.
Proof.
assert (Ex : exists h t, X1 = h :: t) by (clear - NE1; destruct X1 as [| h t]; [congruence | eauto]).
destruct Ex as [h1 [X1a EX]]. rewrite EX.
destruct (@exists_last _ (h1 :: X1a) ltac:(discriminate)) as [X1b [t1 ET]].
exists h1, X1a, X1b, t1; repeat split; auto.
- apply (mo_closed _ _ _ M c l h1 Hc), cycc; rewrite EX; apply cyc_next_adj; exists [], (X1a ++ r :: X2); reflexivity.
- apply (mo_closed _ _ _ M c t1 r Hc), cycc; rewrite EX, ET; apply cyc_next_adj; exists (l :: X1b), X2.
  simpl; try rewrite <- app_assoc; reflexivity.
Qed.

Lemma X2_ends : exists h2 X2a X2b t2, X2 = h2 :: X2a /\ X2 = X2b ++ [t2] /\ snd r = fst h2 /\ snd t2 = fst l.
Proof.
assert (Ex : exists h t, X2 = h :: t) by (clear - NE2; destruct X2 as [| h t]; [congruence | eauto]).
destruct Ex as [h2 [X2a EX]]. rewrite EX.
destruct (@exists_last _ (h2 :: X2a) ltac:(discriminate)) as [X2b [t2 ET]].
exists h2, X2a, X2b, t2; repeat split; auto.
- apply (mo_closed _ _ _ M c r h2 Hc), cycc; rewrite EX; apply cyc_next_adj; exists (l :: X1), X2a.
  simpl; try rewrite <- app_assoc; reflexivity.
- apply (mo_closed _ _ _ M c t2 l Hc), cycc; rewrite EX, ET; right; exists (X1 ++ r :: X2b).
  simpl; try rewrite <- app_assoc; reflexivity.
Qed.

Lemma nodup_app_l {X : Type} (a b : list X) : NoDup (a ++ b) -> NoDup a.
Proof.
induction a as [| y a IH]; intro N; [constructor |]; simpl in N; apply NoDup_cons_iff in N.
constructor; [intro H; apply (proj1 N), in_or_app; now left | apply IH, N].
Qed.
Lemma nodup_app_r {X : Type} (a b : list X) : NoDup (a ++ b) -> NoDup b.
Proof. induction a as [| y a IH]; intro N; [exact N |]; simpl in N; apply NoDup_cons_iff in N; apply IH, N. Qed.

Lemma ND1 : NoDup X1.
Proof. assert (N := NDc); apply NoDup_cons_iff in N; exact (nodup_app_l _ _ (proj2 N)). Qed.
Lemma ND2 : NoDup X2.
Proof.
assert (N := NDc); apply NoDup_cons_iff in N; destruct N as [_ N].
apply nodup_app_r in N; apply NoDup_cons_iff in N; exact (proj2 N).
Qed.

Lemma cyc_next_rev (c0 : list Line) (x y : Line) : cyc_next c0 x y -> cyc_next (rev c0) y x.
Proof.
intros [[a [b E]] | [m E]]; subst c0.
- left; exists (rev b), (rev a); rewrite rev_app_distr; simpl; rewrite <- !app_assoc; reflexivity.
- right; exists (rev m); simpl; rewrite rev_app_distr; reflexivity.
Qed.

(** 直前も一意 *)
Lemma cyc_prev_functional (c0 : list Line) (x1 x2 y : Line) :
  NoDup c0 -> cyc_next c0 x1 y -> cyc_next c0 x2 y -> x1 = x2.
Proof.
intros N H1 H2; apply (cyc_next_functional (rev c0) y); [apply NoDup_rev, N | |]; apply cyc_next_rev; assumption.
Qed.

(** cc の中で l, r を含まない「直後」は X1 か X2 の中の隣接 *)
Lemma cyc_cc_parts (u v : Line) : cyc_next cc u v -> u <> l -> u <> r -> v <> l -> v <> r -> adj X1 u v \/ adj X2 u v.
Proof.
intros [[a [b E]] | [m E]] N1 N2 N3 N4.
- destruct a as [| a0 a]; simpl in E; injection E as E0 E; [congruence |].
  exact (parts_adj X1 X2 r u v a b E N2 N4).
- injection E as E0 _; congruence.
Qed.

Local Notation N := (next_around C).
Local Notation N' := (next_around Cs).
Local Notation surv x := (x <> l /\ x <> r).

Lemma in_Cs_rest (c0 : Circuit) : In c0 C -> c0 <> c -> In c0 Cs.
Proof. intros H N0; right; right; apply in_in_remove; auto. Qed.

Lemma Cs_cases (c0 : Circuit) : In c0 Cs -> c0 = X1 \/ c0 = X2 \/ (In c0 C /\ c0 <> c).
Proof. intros [E | [E | H]]; [left; congruence | right; left; congruence | right; right; apply in_remove in H; exact H]. Qed.

Lemma rev_eq_l (x : Line) : reverse x = l -> x = r.
Proof. intro E; rewrite <- E, reverse_reverse'; reflexivity. Qed.
Lemma rev_eq_r (x : Line) : reverse x = r -> x = l.
Proof. intro E; destruct x, l; unfold reverse in *; simpl in *; congruence. Qed.

Lemma wrap_of (Z : list Line) (h t : Line) (Za Zb : list Line) :
  Z = h :: Za -> Z = Zb ++ [t] -> Za <> [] -> cyc_next Z t h.
Proof.
intros E1 E2 NA; destruct Zb as [| h' Zb].
- rewrite E1 in E2; injection E2 as _ E; contradiction.
- rewrite E1 in E2; injection E2 as <- E. right; exists Zb; rewrite E1, E; reflexivity.
Qed.

Lemma S_same (x z : Line) : surv x -> surv z -> N x z -> N' x z.
Proof.
intros [Nx1 Nx2] [Nz1 Nz2] [c0 [H0 Hn]].
assert (Hrx : reverse x <> l) by (intro E; apply Nx2, rev_eq_l, E).
assert (Hrx2 : reverse x <> r) by (intro E; apply Nx1, rev_eq_r, E).
destruct (ldec c0 c) as [-> | Nc].
- destruct (cyc_cc_parts _ _ (cyc_next_Rot _ _ _ _ Rc Hn) Hrx Hrx2 Nz1 Nz2) as [A | A].
  + exists X1; split; [now left | apply cyc_next_adj, A].
  + exists X2; split; [right; now left | apply cyc_next_adj, A].
- exists c0; split; [apply in_Cs_rest; auto | exact Hn].
Qed.

Lemma S_toR (x : Line) : N x r -> forall h1 X1a X1b t1, X1 = h1 :: X1a -> X1 = X1b ++ [t1] -> X1a <> [] -> N' x h1.
Proof.
intros [c0 [H0 Hn]] h1 X1a X1b t1 EX1 EX2 NA.
assert (E0 : c0 = c) by exact (circ_of r c0 H0 (proj2 (cyc_next_in _ _ _ Hn)) r_in_c). subst c0.
assert (Et : reverse x = t1).
{ apply (cyc_prev_functional cc _ _ r NDc (cyc_next_Rot _ _ _ _ Rc Hn)).
  rewrite EX2; apply cyc_next_adj; exists (l :: X1b), X2; simpl; try rewrite <- app_assoc; reflexivity. }
exists X1; split; [now left |]. rewrite Et. exact (wrap_of X1 h1 t1 X1a X1b EX1 EX2 NA).
Qed.

Lemma S_toL (x : Line) : N x l -> forall h2 X2a X2b t2, X2 = h2 :: X2a -> X2 = X2b ++ [t2] -> X2a <> [] -> N' x h2.
Proof.
intros [c0 [H0 Hn]] h2 X2a X2b t2 EX1 EX2 NA.
assert (E0 : c0 = c) by exact (circ_of l c0 H0 (proj2 (cyc_next_in _ _ _ Hn)) l_in_c). subst c0.
assert (Et : reverse x = t2).
{ apply (cyc_prev_functional cc _ _ l NDc (cyc_next_Rot _ _ _ _ Rc Hn)).
  rewrite EX2; right; exists (X1 ++ r :: X2b); simpl; try rewrite <- app_assoc; reflexivity. }
exists X2; split; [right; now left |]. rewrite Et. exact (wrap_of X2 h2 t2 X2a X2b EX1 EX2 NA).
Qed.

Lemma D_r (z h1 : Line) (X1a : list Line) : X1 = h1 :: X1a -> N r z -> z = h1.
Proof.
intros EX [c0 [H0 Hn]]. rewrite reverse_reverse' in Hn.
assert (E0 : c0 = c) by exact (circ_of l c0 H0 (proj1 (cyc_next_in _ _ _ Hn)) l_in_c). subst c0.
apply (cyc_next_functional cc l); [exact NDc | exact (cyc_next_Rot _ _ _ _ Rc Hn) |].
rewrite EX; apply cyc_next_adj; exists [], (X1a ++ r :: X2); reflexivity.
Qed.

Lemma D_l (z h2 : Line) (X2a : list Line) : X2 = h2 :: X2a -> N l z -> z = h2.
Proof.
intros EX [c0 [H0 Hn]].
assert (E0 : c0 = c) by exact (circ_of r c0 H0 (proj1 (cyc_next_in _ _ _ Hn)) r_in_c). subst c0.
apply (cyc_next_functional cc r); [exact NDc | exact (cyc_next_Rot _ _ _ _ Rc Hn) |].
rewrite EX; apply cyc_next_adj; exists (l :: X1), X2a; simpl; try rewrite <- app_assoc; reflexivity.
Qed.

Lemma in_parts_surv (x : Line) : In x X1 \/ In x X2 -> surv x.
Proof. destruct ND_parts as (A1 & A2 & A3 & A4 & _); intros [H | H]; split; intro E; subst; tauto. Qed.

Lemma reach_transfer (x y : Line) :
  clos_refl_trans_1n Line N x y -> surv y ->
  forall h1 X1a X1b t1 h2 X2a X2b t2,
  X1 = h1 :: X1a -> X1 = X1b ++ [t1] -> X2 = h2 :: X2a -> X2 = X2b ++ [t2] -> X1a <> [] -> X2a <> [] ->
  (surv x -> clos_refl_trans Line N' x y) /\
  (x = l -> clos_refl_trans Line N' h2 y) /\ (x = r -> clos_refl_trans Line N' h1 y).
Proof.
intros R Sy h1 X1a X1b t1 h2 X2a X2b t2 EX1 EX2 EY1 EY2 NA1 NA2.
assert (Sh1 : surv h1) by (apply in_parts_surv; left; rewrite EX1; now left).
assert (Sh2 : surv h2) by (apply in_parts_surv; right; rewrite EY1; now left).
induction R as [x | x z y Hxz R IH].
- repeat split; intros; [apply rt_refl | subst; tauto | subst; tauto].
- destruct (IH Sy) as [IH1 [IH2 IH3]].
  repeat split.
  + intro Sx. destruct (eq_dline_dec z l) as [-> | Nzl]; [| destruct (eq_dline_dec z r) as [-> | Nzr]].
    * eapply rt_trans; [apply rt_step, (S_toL x Hxz h2 X2a X2b t2 EY1 EY2 NA2) | apply IH2; reflexivity].
    * eapply rt_trans; [apply rt_step, (S_toR x Hxz h1 X1a X1b t1 EX1 EX2 NA1) | apply IH3; reflexivity].
    * eapply rt_trans; [apply rt_step; exact (S_same x z Sx (conj Nzl Nzr) Hxz) | apply IH1; exact (conj Nzl Nzr)].
  + intro Ex; subst x. rewrite <- (D_l z h2 X2a EY1 Hxz). apply IH1. rewrite (D_l z h2 X2a EY1 Hxz); exact Sh2.
  + intro Ex; subst x. rewrite <- (D_r z h1 X1a EX1 Hxz). apply IH1. rewrite (D_r z h1 X1a EX1 Hxz); exact Sh1.
Qed.

Lemma gconn_first (E : list Line) (p t : Point) : gconn E p t -> p <> t -> exists e, In e E /\ InPL p e.
Proof.
intros G N0; inversion G as [| p0 q z He G' Eq1 Eq2]; [congruence |]; subst.
destruct He as [He | He]; [exists (p, q) | exists (q, p)]; split; auto; unfold InPL; simpl; tauto.
Qed.

Lemma len2 (Z : list Line) (h t : Line) (Za Zb : list Line) :
  Z = h :: Za -> Z = Zb ++ [t] -> snd t = fst h -> (forall x, In x Z -> LIn x L) -> 2 <= length Z.
Proof.
intros E1 E2 Ec HL; destruct Za as [| a Za]; [| rewrite E1; simpl; lia].
exfalso. rewrite E1 in E2. destruct Zb as [| b Zb]; [| destruct Zb; discriminate].
injection E2 as <-. apply (noloop_LIn h (HL h ltac:(rewrite E1; now left))); symmetry; exact Ec.
Qed.

Theorem split_ok : MapOK P Ls Cs.
Proof.
destruct X1_ends as [h1 [X1a [X1b [t1 [EX1 [EX2 [Eh1 Et1]]]]]]].
destruct X2_ends as [h2 [X2a [X2b [t2 [EY1 [EY2 [Eh2 Et2]]]]]]].
destruct ND_parts as (A1 & A2 & A3 & A4 & A5).
assert (InX1c : forall x, In x X1 -> In x c) by (intros x H; apply In_c; right; apply in_or_app; now left).
assert (InX2c : forall x, In x X2 -> In x c) by (intros x H; apply In_c; right; apply in_or_app; right; now right).
constructor.
- intros p x Hx Hp; apply Ls_spec in Hx; exact (mo_LP _ _ _ M p x (proj1 Hx) Hp).
- intros p Hp.
  assert (Hp0 : In (fst l) P /\ In (snd l) P).
  { destruct (LIn_cases _ _ Hl) as [H | H];
      [split; apply (mo_LP _ _ _ M _ l H); unfold InPL; tauto |
       split; apply (mo_LP _ _ _ M _ r H); unfold InPL, reverse; simpl; tauto]. }
  destruct (Nat.eq_dec p (fst l)) as [-> | Np].
  + apply (gconn_first Ls _ (snd l)); [apply Conn; tauto | apply noloop_LIn, Hl].
  + apply (gconn_first Ls _ (fst l)); [apply Conn; tauto | exact Np].
- intros d Hd; destruct (Ls_not_lr d Hd) as [N1 N2].
  destruct (mo_dart _ _ _ M d (Ls_sub d Hd)) as [c0 [H0 Hdc]].
  destruct (ldec c0 c) as [-> | Nc].
  + apply In_c in Hdc; destruct Hdc as [E | Hdc]; [congruence |].
    apply in_app_or in Hdc; destruct Hdc as [H | [E | H]]; [| congruence |].
    * exists X1; split; [now left | exact H].
    * exists X2; split; [right; now left | exact H].
  + exists c0; split; [apply in_Cs_rest; auto | exact Hdc].
- intros c0 d Hc0 Hd; destruct (Cs_cases c0 Hc0) as [-> | [-> | [HcC Nc]]].
  + apply Surv_parts; now left.
  + apply Surv_parts; now right.
  + apply Surv; [exact (mo_CL _ _ _ M c0 d HcC Hd) | |]; intro E; subst d;
      apply Nc; [exact (circ_of l c0 HcC Hd l_in_c) | exact (circ_of r c0 HcC Hd r_in_c)].
- intros c0 c0' d H0 H0' Hd Hd'.
  destruct (Cs_cases c0 H0) as [-> | [-> | [HcC Nc]]], (Cs_cases c0' H0') as [-> | [-> | [HcC' Nc']]];
    try reflexivity; try exact (mo_uniq _ _ _ M c0 c0' d HcC HcC' Hd Hd'); exfalso.
  + exact (A5 d Hd Hd').
  + exact (Nc' (circ_of d c0' HcC' Hd' (InX1c d Hd))).
  + exact (A5 d Hd' Hd).
  + exact (Nc' (circ_of d c0' HcC' Hd' (InX2c d Hd))).
  + exact (Nc (circ_of d c0 HcC Hd (InX1c d Hd'))).
  + exact (Nc (circ_of d c0 HcC Hd (InX2c d Hd'))).
- intros c0 H0; destruct (Cs_cases c0 H0) as [-> | [-> | [HcC _]]]; [exact ND1 | exact ND2 | exact (mo_nodupc _ _ _ M c0 HcC)].
- intros c0 H0; destruct (Cs_cases c0 H0) as [-> | [-> | [HcC _]]]; [| | exact (mo_len _ _ _ M c0 HcC)].
  + apply (len2 X1 h1 t1 X1a X1b EX1 EX2); [rewrite Et1, <- Eh1; reflexivity |].
    intros x H; exact (mo_CL _ _ _ M c x Hc (InX1c x H)).
  + apply (len2 X2 h2 t2 X2a X2b EY1 EY2); [rewrite Et2, <- Eh2; destruct l; reflexivity |].
    intros x H; exact (mo_CL _ _ _ M c x Hc (InX2c x H)).
- intros c0 d d' H0 Hn; destruct (Cs_cases c0 H0) as [-> | [-> | [HcC _]]]; [| | exact (mo_closed _ _ _ M c0 d d' HcC Hn)].
  + destruct Hn as [[a [b E]] | [m E]].
    * apply (mo_closed _ _ _ M c d d' Hc), cycc, adj_X1; exists a, b; exact E.
    * assert (Ed : d = t1) by (rewrite EX2 in E; destruct (app_inj_tail X1b (d' :: m) t1 d ltac:(rewrite E; reflexivity)); congruence).
      assert (Ed' : d' = h1) by (rewrite EX1 in E; injection E; auto).
      subst; rewrite Et1, <- Eh1; reflexivity.
  + destruct Hn as [[a [b E]] | [m E]].
    * apply (mo_closed _ _ _ M c d d' Hc), cycc, adj_X2; exists a, b; exact E.
    * assert (Ed : d = t2) by (rewrite EY2 in E; destruct (app_inj_tail X2b (d' :: m) t2 d ltac:(rewrite E; reflexivity)); congruence).
      assert (Ed' : d' = h2) by (rewrite EY1 in E; injection E; auto).
      subst; rewrite Et2, <- Eh2; destruct l; reflexivity.
- exact (mo_NoDupP _ _ _ M).
- exact Ls_nd.
- intros x y Hx Hy E; apply Ls_spec in Hx, Hy; apply (mo_ulL _ _ _ M); tauto.
- assert (h1X1 : In h1 X1) by (rewrite EX1; now left).
  assert (h2X2 : In h2 X2) by (rewrite EY1; now left).
  constructor; [| constructor].
  + intros [E | H].
    * apply (A5 h1 h1X1); rewrite E; exact h1X1.
    * apply in_remove in H; destruct H as [H Nc]; apply Nc, (circ_of h1 X1 H h1X1 (InX1c h1 h1X1)).
  + intro H; apply in_remove in H; destruct H as [H Nc]; apply Nc, (circ_of h2 X2 H h2X2 (InX2c h2 h2X2)).
  + apply NoDup_remove_gen, (mo_NoDupC _ _ _ M).
- intros x Hx; apply Ls_spec in Hx; exact (mo_noloop _ _ _ M x (proj1 Hx)).
- intros p d d' Hp [Hd HdL] [Hd' HdL'].
  assert (R := mo_vertex _ _ _ M p d d' Hp (conj Hd (Ls_sub d HdL)) (conj Hd' (Ls_sub d' HdL'))).
  apply clos_rt_rt1n in R.
  assert (NA1 : X1a <> []).
  { intro E; assert (Le := len2 X1 h1 t1 X1a X1b EX1 EX2 ltac:(rewrite Et1, <- Eh1; reflexivity)
      (fun x H => mo_CL _ _ _ M c x Hc (InX1c x H))); rewrite EX1, E in Le; simpl in Le; lia. }
  assert (NA2 : X2a <> []).
  { intro E; assert (Le := len2 X2 h2 t2 X2a X2b EY1 EY2 ltac:(rewrite Et2, <- Eh2; destruct l; reflexivity)
      (fun x H => mo_CL _ _ _ M c x Hc (InX2c x H))); rewrite EY1, E in Le; simpl in Le; lia. }
  exact (proj1 (reach_transfer d d' R (Ls_not_lr d' HdL') h1 X1a X1b t1 h2 X2a X2b t2 EX1 EX2 EY1 EY2 NA1 NA2) (Ls_not_lr d HdL)).
- exact Conn.
Qed.

End Split.

(** X2 についても、l と r の役割を入れ替えて同じ *)
Lemma X2_nonempty (P : list Point) (L : list Line) (C : list Circuit) (c : Circuit) (l : Line) (X1 X2 : list Line)
  (Ls : list Line) :
  MapOK P L C -> LIn l L -> In c C -> Rot c (l :: X1 ++ reverse l :: X2) ->
  (forall x, In x Ls <-> In x L /\ x <> l /\ x <> reverse l) -> gconnected P Ls -> X2 <> [].
Proof.
intros M Hl Hc Rc Ls_spec Conn.
assert (R' : Rot c (reverse l :: X2 ++ reverse (reverse l) :: X1)).
{ rewrite reverse_reverse'.
  apply (Rot_trans _ _ _ Rc). change (l :: X1 ++ reverse l :: X2) with ([l] ++ X1 ++ reverse l :: X2).
  rewrite app_assoc. apply (Rot_app (([l] ++ X1)) (reverse l :: X2)). }
assert (S' : forall x, In x Ls <-> In x L /\ x <> reverse l /\ x <> reverse (reverse l))
  by (intro x; rewrite Ls_spec, reverse_reverse'; tauto).
exact (X1_nonempty P L C c (reverse l) X2 X1 M (LIn_reverse _ _ Hl) Hc R' Ls S' Conn).
Qed.

(** ** 結論：球面では、両側が同じ Circuit の Line を外すと連結でなくなる *)

Theorem same_face_bridge (P : list Point) (L : list Line) (C : list Circuit) (c : Circuit) (l : Line) :
  MapOK P L C -> length P + length C = length L + 2 ->
  LIn l L -> In c C -> In l c -> In (reverse l) c ->
  ~ gconnected P (remove eq_dline_dec (reverse l) (remove eq_dline_dec l L)).
Proof.
intros M Eu Hl Hc I1 I2 Conn.
set (Ls := remove eq_dline_dec (reverse l) (remove eq_dline_dec l L)).
assert (Ls_spec : forall x, In x Ls <-> In x L /\ x <> l /\ x <> reverse l).
{ intro x; unfold Ls; split.
  - intro H; apply in_remove in H; destruct H as [H N2]; apply in_remove in H; tauto.
  - intros [H [N1 N2]]; apply in_in_remove; [exact N2 | apply in_in_remove; assumption]. }
assert (Ls_nd : NoDup Ls) by (apply NoDup_remove_gen, NoDup_remove_gen, (mo_NoDupL _ _ _ M)).
destruct (in_split l c I1) as [A [B E]].
assert (R1 : Rot c (l :: B ++ A)) by (rewrite E; apply split_rot).
assert (Nrl : reverse l <> l).
{ apply reverse_neq. destruct (LIn_cases _ _ Hl) as [H | H]; [exact (mo_noloop _ _ _ M l H) |].
  assert (N := mo_noloop _ _ _ M _ H); destruct l; unfold reverse in N; simpl in *; congruence. }
assert (I3 : In (reverse l) (B ++ A)).
{ apply (Permutation_in _ (RotPerm _ _ R1)) in I2; destruct I2 as [E' | H]; [congruence | exact H]. }
destruct (in_split _ _ I3) as [X1 [X2 E2]].
rewrite E2 in R1.
assert (NE1 := X1_nonempty P L C c l X1 X2 M Hl Hc R1 Ls Ls_spec Conn).
assert (NE2 := X2_nonempty P L C c l X1 X2 Ls M Hl Hc R1 Ls_spec Conn).
assert (M' := split_ok P L C c l X1 X2 M Hl Hc R1 Ls Ls_spec Ls_nd NE1 NE2 Conn).
assert (Le := map_euler _ _ _ M').
(* |Cs| = |C| + 1、|Ls| + 1 = |L| *)
assert (EC : length (Cs C c X1 X2) = S (length C)).
{ unfold Cs; cbn [length]. assert (H := remove_length_in (list_eq_dec eq_dline_dec) c C (mo_NoDupC _ _ _ M) Hc). exact (f_equal S H). }
assert (EL : S (length Ls) = length L).
{ unfold Ls; destruct (LIn_cases _ _ Hl) as [H | H].
  - rewrite notin_remove.
    + apply remove_length_in; [exact (mo_NoDupL _ _ _ M) | exact H].
    + intro H'; apply in_remove in H'; destruct H' as [H' _].
      apply Nrl, (mo_ulL _ _ _ M _ _ H' H). constructor 2; apply reverse_reverse'.
  - rewrite (notin_remove _ L l) by (intro H'; apply Nrl; symmetry; apply (mo_ulL _ _ _ M _ _ H' H); constructor 2; reflexivity).
    apply remove_length_in; [exact (mo_NoDupL _ _ _ M) | exact H]. }
rewrite EC in Le. lia.
Qed.
