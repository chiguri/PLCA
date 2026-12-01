(** * 組合せ地図のオイラー標数：連結なら |P| − |L| + |C| ≤ 2

    Point を頂点、Line を辺、Circuit を面の境界とみなした「地図」について、
    頂点条件と連結性があれば |P| + |C| ≤ |L| + 2 となることを示す。
    両側が別の Circuit になっている Line があれば、それを取り除いて 2 つの Circuit をつなぐ（|L| と |C| が 1 ずつ減る）。
    なければ Circuit は高々 1 つで、連結なグラフの辺の数の下限（Graph.v）から従う。 *)

From Stdlib Require Import List Relations Lia.
From PLCA Require Import Rotate PLCAobject PLCAvertex Graph.
Import ListNotations.

(** ** リストの補助 *)

Lemma split_rot (A B : list Line) (d : Line) : Rot (A ++ d :: B) (d :: B ++ A).
Proof. rewrite app_comm_cons; apply (Rot_app A (d :: B)). Qed.

(** NoDup な閉じた列で「直後」は一意 *)
Lemma cyc_next_functional (c : Circuit) (x y1 y2 : Line) :
  NoDup c -> cyc_next c x y1 -> cyc_next c x y2 -> y1 = y2.
Proof.
intros Hnd H1 H2.
assert (Key : forall A B A' B', NoDup (A ++ x :: B) -> A ++ x :: B = A' ++ x :: B' -> A = A' /\ B = B').
{ clear. intros A; induction A as [| a A IH]; intros B A' B' Hnd E.
  - destruct A' as [| a' A']; simpl in E; inversion E; subst; [split; reflexivity |].
    exfalso; inversion Hnd; subst; match goal with H : ~ In _ _ |- _ => apply H end.
    apply in_or_app; right; left; reflexivity.
  - destruct A' as [| a' A']; simpl in E; inversion E; subst.
    + exfalso; inversion Hnd; subst; match goal with H : ~ In _ _ |- _ => apply H end.
      apply in_or_app; right; left; reflexivity.
    + inversion Hnd; subst.
      match goal with H : NoDup (A ++ _) |- _ => destruct (IH B A' B' H ltac:(assumption)) as [-> ->] end.
      split; reflexivity. }
destruct H1 as [[A [B E1]] | [M E1]], H2 as [[A' [B' E2]] | [M' E2]]; subst c.
- destruct (Key A (y1 :: B) A' (y2 :: B') Hnd E2) as [_ E]; congruence.
- (* x が途中にあり、かつ末尾にもある：NoDup に反する *)
  change (y2 :: M' ++ [x]) with ((y2 :: M') ++ [x]) in E2.
  rewrite <- (app_nil_r ((y2 :: M') ++ [x])) in E2. rewrite <- app_assoc in E2.
  destruct (Key A (y1 :: B) (y2 :: M') [] Hnd E2) as [_ E]; discriminate.
- change (y1 :: M ++ [x]) with ((y1 :: M) ++ [x]) in Hnd, E2.
  rewrite <- (app_nil_r ((y1 :: M) ++ [x])) in Hnd, E2. rewrite <- app_assoc in Hnd, E2.
  destruct (Key (y1 :: M) [] A' (y2 :: B') Hnd E2) as [_ E]; discriminate.
- injection E2 as -> _; reflexivity.
Qed.

(** 道（連続する向きつき Line の列）は端点をグラフでつなぐ *)
Fixpoint walk (a : Point) (ds : list Line) (b : Point) : Prop :=
  match ds with
  | [] => a = b
  | d :: ds' => fst d = a /\ walk (snd d) ds' b
  end.

Lemma walk_app (a b c : Point) (X Y : list Line) : walk a X b -> walk b Y c -> walk a (X ++ Y) c.
Proof. revert a; induction X as [| d X IH]; intros a H1 H2; simpl in *; [subst; exact H2 | split; [tauto | apply IH; tauto]]. Qed.

Lemma walk_gconn (E : list Line) (a b : Point) (ds : list Line) :
  (forall d, In d ds -> In d E \/ In (reverse d) E) -> walk a ds b -> gconn E a b.
Proof.
revert a; induction ds as [| d ds IH]; intros a HE W; simpl in W; [subst; constructor |].
destruct W as [<- W]. apply (g_step _ _ (snd d)).
- destruct (HE d (or_introl eq_refl)) as [H | H]; [left; destruct d; exact H | right; destruct d; exact H].
- apply IH; [intros; apply HE; now right | exact W].
Qed.

(** ** 地図の条件 *)

Record MapOK (P : list Point) (L : list Line) (C : list Circuit) : Prop := {
  mo_LP : forall p l, In l L -> InPL p l -> In p P;
  mo_PL : forall p, In p P -> exists l, In l L /\ InPL p l;
  mo_dart : forall d, LIn d L -> exists c, In c C /\ In d c;
  mo_CL : forall c d, In c C -> In d c -> LIn d L;
  mo_uniq : forall c1 c2 d, In c1 C -> In c2 C -> In d c1 -> In d c2 -> c1 = c2;
  mo_nodupc : forall c, In c C -> NoDup c;
  mo_len : forall c, In c C -> 2 <= length c;
  mo_closed : forall c d d', In c C -> cyc_next c d d' -> snd d = fst d';
  mo_NoDupP : NoDup P;
  mo_NoDupL : NoDup L;
  mo_ulL : forall l1 l2, In l1 L -> In l2 L -> eq_ul l1 l2 -> l1 = l2;
  mo_NoDupC : NoDup C;
  mo_noloop : forall l, In l L -> fst l <> snd l;
  mo_vertex : PLCAvertex P L C;
  mo_conn : gconnected P L
}.

Lemma LIn_iff' (d : Line) (K : list Line) : LIn d K <-> In d K \/ In (reverse d) K.
Proof. split; [apply LIn_cases | intros [H | H]; [now apply In_LIn | now apply In_LIn_rev]]. Qed.

Lemma reverse_neq (l : Line) : fst l <> snd l -> reverse l <> l.
Proof. destruct l as [a b]; unfold reverse; simpl; intros N E; injection E; intros; congruence. Qed.

Lemma remove_length_in {X : Type} (dec : forall x y : X, {x = y} + {x <> y}) (x : X) (K : list X) :
  NoDup K -> In x K -> S (length (remove dec x K)) = length K.
Proof.
intros Hnd Hx; induction Hnd as [| y K Hy Hnd IH]; [contradiction |].
simpl; destruct (dec x y) as [-> | N].
- rewrite notin_remove; auto.
- simpl; destruct Hx as [E | Hx]; [congruence | rewrite (IH Hx); reflexivity].
Qed.

Lemma NoDup_remove_gen {X : Type} (dec : forall x y : X, {x = y} + {x <> y}) (x : X) (K : list X) :
  NoDup K -> NoDup (remove dec x K).
Proof.
induction 1 as [| y K Hy Hnd IH]; simpl; [constructor |].
destruct (dec x y); [exact IH | constructor; [| exact IH]].
intro H; apply Hy; exact (proj1 (in_remove _ _ _ _ H)).
Qed.

(** すべての Line の両向きが同じ Circuit にあるなら、Circuit は高々 1 つ *)
Lemma single_face (P : list Point) (L : list Line) (C : list Circuit) :
  MapOK P L C ->
  (forall d c1 c2, In c1 C -> In c2 C -> In d c1 -> In (reverse d) c2 -> c1 = c2) ->
  length C <= 1.
Proof.
intros M Same.
destruct C as [| c [| c' C]]; simpl; try lia.
exfalso.
assert (Hc : In c (c :: c' :: C)) by (left; reflexivity).
assert (Hc' : In c' (c :: c' :: C)) by (right; left; reflexivity).
assert (Ncc : c <> c').
{ intro E; subst; assert (H := mo_NoDupC _ _ _ M); inversion H; simpl in *; tauto. }
set (CC := c :: c' :: C) in *.
assert (InP : forall d, LIn d L -> In (fst d) P).
{ intros d Hd; apply LIn_cases in Hd; destruct Hd as [H | H].
  - apply (mo_LP _ _ _ M _ d H); unfold InPL; now left.
  - apply (mo_LP _ _ _ M _ (reverse d) H); destruct d; unfold InPL, reverse; simpl; now right. }
(* c は next_around で閉じている *)
assert (Clo : forall x y, In x c -> next_around CC x y -> In y c).
{ intros x y Hx [c0 [H0 N0]].
  assert (Hr : In (reverse x) c0) by exact (proj1 (cyc_next_in _ _ _ N0)).
  assert (E : c0 = c) by (symmetry; exact (Same x c c0 Hc H0 Hx Hr)).
  subst; exact (proj2 (cyc_next_in _ _ _ N0)). }
assert (CloR : forall x y, In x c -> clos_refl_trans Line (next_around CC) x y -> In y c).
{ intros x y Hx R; induction R; eauto. }
(* c を通る点から出る Line はすべて c にある *)
assert (AtP : forall p, (exists d, In d c /\ fst d = p) -> forall e, fst e = p -> LIn e L -> In e c).
{ intros p [d [Hd Hdp]] e He HeL.
  assert (HdL : LIn d L) by exact (mo_CL _ _ _ M c d Hc Hd).
  apply (CloR d e Hd). apply (mo_vertex _ _ _ M p); [rewrite <- Hdp; apply InP, HdL | split; auto | split; auto]. }
(* すべての点に、c の Line が出ている *)
destruct c as [| d0 c0]; [simpl in *; assert (Hl := mo_len _ _ _ M _ Hc); simpl in Hl; lia |].
assert (All : forall q, In q P -> exists d, In d (d0 :: c0) /\ fst d = q).
{ intros q Hq.
  assert (Hp0 : In (fst d0) P) by (apply InP, (mo_CL _ _ _ M _ d0 Hc); left; reflexivity).
  assert (G := mo_conn _ _ _ M (fst d0) q Hp0 Hq).
  assert (Start : exists d, In d (d0 :: c0) /\ fst d = fst d0) by (exists d0; split; [left |]; reflexivity).
  revert Start; clear Hq Hp0; induction G as [p | p p2 r Hedge G IH]; intro Hs; [exact Hs |].
  apply IH.
  set (e := (p, p2)).
  assert (HeL : LIn e L) by (apply LIn_iff'; destruct Hedge as [H | H]; [now left | right; exact H]).
  assert (He : In e (d0 :: c0)) by (apply (AtP p Hs e eq_refl HeL)).
  destruct (mo_dart _ _ _ M (reverse e) (LIn_reverse _ _ HeL)) as [c2 [H2 Hr2]].
  assert (E := Same e _ c2 Hc H2 He Hr2). subst c2.
  exists (reverse e); split; [exact Hr2 | reflexivity]. }
destruct c' as [| d' c''].
- assert (Hl := mo_len _ _ _ M _ Hc'); simpl in Hl; lia.
- assert (Hd'L : LIn d' L) by (apply (mo_CL _ _ _ M _ d' Hc'); left; reflexivity).
  assert (Hd' : In d' (d0 :: c0)) by (apply (AtP (fst d')); [apply All, InP, Hd'L | reflexivity | exact Hd'L]).
  apply Ncc; exact (mo_uniq _ _ _ M _ _ d' Hc Hc' Hd' ltac:(left; reflexivity)).
Qed.

(** ** 両側が別の Circuit である Line を取り除く *)

From Stdlib Require Import Permutation.

Lemma RotPerm (c c' : list Line) : Rot c c' -> Permutation c c'.
Proof. induction 1; [reflexivity | eapply Permutation_trans; [eassumption | apply Permutation_cons_append]]. Qed.

Lemma NoDup_app' (X Y : list Line) : NoDup X -> NoDup Y -> (forall x, In x X -> ~ In x Y) -> NoDup (X ++ Y).
Proof.
induction 1 as [| a X Ha Hnd IH]; intros HY Hd; simpl; [exact HY |].
constructor; [| apply IH; auto; intros; apply Hd; now right].
intro H; apply in_app_or in H; destruct H; [contradiction | exact (Hd a (or_introl eq_refl) H)].
Qed.

Lemma last_default_gen {X : Type} (a : X) (l : list X) (d1 d2 : X) : last (a :: l) d1 = last (a :: l) d2.
Proof. revert a; induction l as [| b l IH]; intro a; [reflexivity | apply (IH b)]. Qed.

Lemma walk_adj (h : Line) (X : list Line) :
  (forall u v, adj (h :: X) u v -> snd u = fst v) -> walk (fst h) (h :: X) (snd (last (h :: X) h)).
Proof.
revert h; induction X as [| h' X IH]; intros h H; [split; reflexivity |].
change (last (h :: h' :: X) h) with (last (h' :: X) h).
cbn [walk]; split; [reflexivity |].
assert (E : snd h = fst h') by (apply H; exists [], X; reflexivity).
rewrite E, (last_default_gen h' X h h').
apply IH; intros u v [a [b Eab]]; apply H; exists (h :: a), b; rewrite Eab; reflexivity.
Qed.

Section Delete.

Variables (P : list Point) (L : list Line) (C : list Circuit).
Variables (c1 c2 : Circuit) (l : Line) (A1 B1 A2 B2 : list Line).

Hypothesis M : MapOK P L C.
Hypothesis Hl : In l L.
Hypothesis Hc1 : In c1 C.
Hypothesis Hc2 : In c2 C.
Hypothesis Ne : c1 <> c2.
Hypothesis E1 : c1 = A1 ++ l :: B1.
Hypothesis E2 : c2 = A2 ++ reverse l :: B2.

Local Notation r := (reverse l).
Local Notation X := (B1 ++ A1).
Local Notation Y := (B2 ++ A2).
Local Notation m := ((B1 ++ A1) ++ (B2 ++ A2)).
Local Notation ldec := (list_eq_dec eq_dline_dec).
Definition L' := remove eq_dline_dec l L.
Definition C' := m :: remove ldec c2 (remove ldec c1 C).

Lemma R1 : Rot c1 (l :: X).
Proof. rewrite E1; apply split_rot. Qed.
Lemma R2 : Rot c2 (r :: Y).
Proof. rewrite E2; apply split_rot. Qed.

Lemma ND1 : NoDup (l :: X).
Proof. apply (Permutation_NoDup (RotPerm _ _ R1)), (mo_nodupc _ _ _ M c1 Hc1). Qed.
Lemma ND2 : NoDup (r :: Y).
Proof. apply (Permutation_NoDup (RotPerm _ _ R2)), (mo_nodupc _ _ _ M c2 Hc2). Qed.

Lemma InX (x : Line) : In x X -> In x c1.
Proof. intro H; apply (Permutation_in _ (Permutation_sym (RotPerm _ _ R1))); now right. Qed.
Lemma InY (x : Line) : In x Y -> In x c2.
Proof. intro H; apply (Permutation_in _ (Permutation_sym (RotPerm _ _ R2))); now right. Qed.
Lemma Inc1 (x : Line) : In x c1 -> x = l \/ In x X.
Proof. intro H; apply (Permutation_in _ (RotPerm _ _ R1)) in H; destruct H; [left; congruence | now right]. Qed.
Lemma Inc2 (x : Line) : In x c2 -> x = r \/ In x Y.
Proof. intro H; apply (Permutation_in _ (RotPerm _ _ R2)) in H; destruct H; [left; congruence | now right]. Qed.

Lemma l_in_c1 : In l c1.
Proof. rewrite E1; apply in_or_app; right; now left. Qed.
Lemma r_in_c2 : In r c2.
Proof. rewrite E2; apply in_or_app; right; now left. Qed.
Lemma l_notin_X : ~ In l X.
Proof. intro H; assert (N := ND1); inversion N; contradiction. Qed.
Lemma r_notin_Y : ~ In r Y.
Proof. intro H; assert (N := ND2); inversion N; contradiction. Qed.
Lemma l_notin_c2 : ~ In l c2.
Proof. intro H; apply Ne, (mo_uniq _ _ _ M c1 c2 l Hc1 Hc2 l_in_c1 H). Qed.
Lemma r_notin_c1 : ~ In r c1.
Proof. intro H; apply Ne, (mo_uniq _ _ _ M c1 c2 r Hc1 Hc2 H r_in_c2). Qed.
Lemma r_neq_l : r <> l.
Proof. apply reverse_neq, (mo_noloop _ _ _ M l Hl). Qed.

Lemma cyc1 (u v : Line) : cyc_next (l :: X) u v -> cyc_next c1 u v.
Proof. apply cyc_next_Rot, Rot_sym, R1. Qed.
Lemma cyc2 (u v : Line) : cyc_next (r :: Y) u v -> cyc_next c2 u v.
Proof. apply cyc_next_Rot, Rot_sym, R2. Qed.

Lemma Xne : X <> [].
Proof.
intro E; assert (H := mo_len _ _ _ M c1 Hc1).
rewrite (Permutation_length (RotPerm _ _ R1)), E in H; simpl in H; lia.
Qed.
Lemma Yne : Y <> [].
Proof.
intro E; assert (H := mo_len _ _ _ M c2 Hc2).
rewrite (Permutation_length (RotPerm _ _ R2)), E in H; simpl in H; lia.
Qed.

(** 生き残る Line（l, r 以外）は L' に入っている *)
Lemma Surv (x : Line) : LIn x L -> x <> l -> x <> r -> LIn x L'.
Proof.
intros H N1 N2; apply LIn_cases in H; apply LIn_iff'; unfold L'.
destruct H as [H | H]; [left | right]; apply in_in_remove; auto.
intro E; apply N2; rewrite <- E; symmetry; apply reverse_reverse'.
Qed.

Lemma L'_sub (x : Line) : LIn x L' -> LIn x L.
Proof.
intro H; apply LIn_cases in H; apply LIn_iff'; unfold L' in H.
destruct H as [H | H]; apply in_remove in H; [left | right]; tauto.
Qed.

Lemma L'_not_lr (x : Line) : LIn x L' -> x <> l /\ x <> r.
Proof.
intro H; apply LIn_cases in H; unfold L' in H.
assert (Rl : forall y, In y L -> y <> l -> eq_ul y l -> False).
{ intros y Hy N E; apply N, (mo_ulL _ _ _ M y l Hy Hl E). }
destruct H as [H | H]; apply in_remove in H; destruct H as [H N]; split; intro E; subst x.
- contradiction.
- apply (Rl r H N); apply reverse_ul; apply reverse_reverse'.
- apply (Rl r H N); apply reverse_ul; apply reverse_reverse'.
- rewrite reverse_reverse' in N; contradiction.
Qed.

Lemma Surv_c (c : Circuit) (x : Line) : In c C -> In x c -> x <> l -> x <> r -> LIn x L'.
Proof. intros Hc Hx N1 N2; apply Surv; auto; exact (mo_CL _ _ _ M c x Hc Hx). Qed.

Lemma InX_ne (x : Line) : In x X -> x <> l /\ x <> r.
Proof.
intro H; split; intro E; rewrite E in H.
- exact (l_notin_X H).
- exact (r_notin_c1 (InX _ H)).
Qed.
Lemma InY_ne (x : Line) : In x Y -> x <> l /\ x <> r.
Proof.
intro H; split; intro E; rewrite E in H.
- exact (l_notin_c2 (InY _ H)).
- exact (r_notin_Y H).
Qed.

(** X・Y の両端 *)
Lemma X_ends : exists hX X1 X2 tX, X = hX :: X1 /\ X = X2 ++ [tX] /\ snd l = fst hX /\ snd tX = fst l.
Proof.
destruct X as [| hX X1] eqn:EX; [exfalso; apply Xne, EX |].
destruct (@exists_last _ (hX :: X1) ltac:(discriminate)) as [X2 [tX ET]].
exists hX, X1, X2, tX; repeat split; auto.
- apply (mo_closed _ _ _ M c1 l hX Hc1), cyc1; rewrite EX; apply cyc_next_adj; exists [], X1; reflexivity.
- apply (mo_closed _ _ _ M c1 tX l Hc1), cyc1; rewrite EX, ET; right; exists X2; reflexivity.
Qed.

Lemma Y_ends : exists hY Y1 Y2 tY, Y = hY :: Y1 /\ Y = Y2 ++ [tY] /\ snd r = fst hY /\ snd tY = fst r.
Proof.
destruct Y as [| hY Y1] eqn:EY; [exfalso; apply Yne, EY |].
destruct (@exists_last _ (hY :: Y1) ltac:(discriminate)) as [Y2 [tY ET]].
exists hY, Y1, Y2, tY; repeat split; auto.
- apply (mo_closed _ _ _ M c2 r hY Hc2), cyc2; rewrite EY; apply cyc_next_adj; exists [], Y1; reflexivity.
- apply (mo_closed _ _ _ M c2 tY r Hc2), cyc2; rewrite EY, ET; right; exists Y2; reflexivity.
Qed.

Lemma in_C'_m : In m C'.
Proof. left; reflexivity. Qed.

Lemma in_C'_rest (c : Circuit) : In c C -> c <> c1 -> c <> c2 -> In c C'.
Proof. intros H N1 N2; right; apply in_in_remove; auto; apply in_in_remove; auto. Qed.

Lemma C'_cases (c : Circuit) : In c C' -> c = m \/ (In c C /\ c <> c1 /\ c <> c2).
Proof.
intros [E | H]; [left; congruence | right].
apply in_remove in H; destruct H as [H N2]; apply in_remove in H; tauto.
Qed.

(** l :: X の中で、l を含まない「直後」は X の中の隣接 *)
Lemma cyc_lX_adj (u v : Line) : cyc_next (l :: X) u v -> u <> l -> v <> l -> adj X u v.
Proof.
intros [[A [B E]] | [N E]] Nu Nv.
- destruct A as [| a A]; simpl in E; injection E as Q1 Q2; [congruence |].
  exists A, B; exact Q2.
- injection E as Q1 _; congruence.
Qed.

Lemma cyc_rY_adj (u v : Line) : cyc_next (r :: Y) u v -> u <> r -> v <> r -> adj Y u v.
Proof.
intros [[A [B E]] | [N E]] Nu Nv.
- destruct A as [| a A]; simpl in E; injection E as Q1 Q2; [congruence |].
  exists A, B; exact Q2.
- injection E as Q1 _; congruence.
Qed.

(** l の直前の Line は X の末尾 *)
Lemma pred_l (u tX : Line) (X2 : list Line) : X = X2 ++ [tX] -> cyc_next (l :: X) u l -> u = tX.
Proof.
intros EX [[A [B E]] | [N E]].
- exfalso; destruct A as [| a A]; simpl in E; injection E as Q1 Q2.
  + apply l_notin_X; rewrite Q2; left; reflexivity.
  + apply l_notin_X; rewrite Q2; apply in_or_app; right; right; left; reflexivity.
- injection E as E. rewrite EX in E. apply app_inj_tail in E; destruct E as [_ E]; congruence.
Qed.

Lemma pred_r (u tY : Line) (Y2 : list Line) : Y = Y2 ++ [tY] -> cyc_next (r :: Y) u r -> u = tY.
Proof.
intros EY [[A [B E]] | [N E]].
- exfalso; destruct A as [| a A]; simpl in E; injection E as Q1 Q2.
  + apply r_notin_Y; rewrite Q2; left; reflexivity.
  + apply r_notin_Y; rewrite Q2; apply in_or_app; right; right; left; reflexivity.
- injection E as E. rewrite EY in E. apply app_inj_tail in E; destruct E as [_ E]; congruence.
Qed.

Lemma circ_of (x : Line) (c0 : Circuit) : In c0 C -> In x c0 -> In x c1 -> c0 = c1.
Proof. intros H0 Hx H1; exact (mo_uniq _ _ _ M c0 c1 x H0 Hc1 Hx H1). Qed.
Lemma circ_of2 (x : Line) (c0 : Circuit) : In c0 C -> In x c0 -> In x c2 -> c0 = c2.
Proof. intros H0 Hx H2; exact (mo_uniq _ _ _ M c0 c2 x H0 Hc2 Hx H2). Qed.

Lemma rev_eq_l (x : Line) : reverse x = l -> x = r.
Proof. intro E; rewrite <- E, reverse_reverse'; reflexivity. Qed.
Lemma rev_eq_r (x : Line) : reverse x = r -> x = l.
Proof. intro E; destruct x, l; unfold reverse in *; simpl in *; congruence. Qed.

Local Notation N := (next_around C).
Local Notation N' := (next_around C').
Local Notation surv x := (x <> l /\ x <> r).

Lemma S_same (x z : Line) : surv x -> surv z -> N x z -> N' x z.
Proof.
intros [Nx1 Nx2] [Nz1 Nz2] [c0 [H0 Hn]].
assert (Hrx : reverse x <> l) by (intro E; apply Nx2, rev_eq_l, E).
destruct (ldec c0 c1) as [-> | N1]; [| destruct (ldec c0 c2) as [-> | N2]].
- exists m; split; [exact in_C'_m |].
  apply cyc_next_adj, adj_app_l, cyc_lX_adj; auto.
  apply (cyc_next_Rot _ _ _ _ R1 Hn).
- assert (Hrx2 : reverse x <> r) by (intro E; apply Nx1, rev_eq_r, E).
  exists m; split; [exact in_C'_m |].
  apply cyc_next_adj, adj_app_r, cyc_rY_adj; auto.
  apply (cyc_next_Rot _ _ _ _ R2 Hn).
- exists c0; split; [apply in_C'_rest; auto | exact Hn].
Qed.

Lemma S_toL (x : Line) : surv x -> N x l -> forall hY Y1 X2 tX, Y = hY :: Y1 -> X = X2 ++ [tX] -> N' x hY.
Proof.
intros _ [c0 [H0 Hn]] hY Y1 X2 tX EY EX.
assert (E0 : c0 = c1) by exact (circ_of l c0 H0 (proj2 (cyc_next_in _ _ _ Hn)) l_in_c1). subst c0.
assert (Et := pred_l _ _ _ EX (cyc_next_Rot _ _ _ _ R1 Hn)).
exists m; split; [exact in_C'_m |]. rewrite Et, EX, EY. apply cyc_next_adj, adj_junction.
Qed.

Lemma S_toR (x : Line) : surv x -> N x r -> forall hX X1 Y2 tY, X = hX :: X1 -> Y = Y2 ++ [tY] -> N' x hX.
Proof.
intros _ [c0 [H0 Hn]] hX X1 Y2 tY EX EY.
assert (E0 : c0 = c2) by exact (circ_of2 r c0 H0 (proj2 (cyc_next_in _ _ _ Hn)) r_in_c2). subst c0.
assert (Et := pred_r _ _ _ EY (cyc_next_Rot _ _ _ _ R2 Hn)).
exists m; split; [exact in_C'_m |]. rewrite Et, EX, EY. apply cyc_next_wrap.
Qed.

Lemma D_l (z hY : Line) (Y1 : list Line) : Y = hY :: Y1 -> N l z -> z = hY.
Proof.
intros EY [c0 [H0 Hn]].
assert (E0 : c0 = c2) by exact (circ_of2 r c0 H0 (proj1 (cyc_next_in _ _ _ Hn)) r_in_c2). subst c0.
apply (cyc_next_functional (r :: Y) r); [exact ND2 | exact (cyc_next_Rot _ _ _ _ R2 Hn) |].
rewrite EY; apply cyc_next_adj; exists [], Y1; reflexivity.
Qed.

Lemma D_r (z hX : Line) (X1 : list Line) : X = hX :: X1 -> N r z -> z = hX.
Proof.
intros EX [c0 [H0 Hn]]. rewrite reverse_reverse' in Hn.
assert (E0 : c0 = c1) by exact (circ_of l c0 H0 (proj1 (cyc_next_in _ _ _ Hn)) l_in_c1). subst c0.
apply (cyc_next_functional (l :: X) l); [exact ND1 | exact (cyc_next_Rot _ _ _ _ R1 Hn) |].
rewrite EX; apply cyc_next_adj; exists [], X1; reflexivity.
Qed.

Lemma reach_transfer (x y : Line) :
  clos_refl_trans_1n Line N x y -> surv y ->
  forall hX X1 X2 tX hY Y1 Y2 tY,
  X = hX :: X1 -> X = X2 ++ [tX] -> Y = hY :: Y1 -> Y = Y2 ++ [tY] ->
  (surv x -> clos_refl_trans Line N' x y) /\
  (x = l -> clos_refl_trans Line N' hY y) /\ (x = r -> clos_refl_trans Line N' hX y).
Proof.
intros R Sy hX X1 X2 tX hY Y1 Y2 tY EX1 EX2 EY1 EY2.
assert (ShX : surv hX) by (apply InX_ne; rewrite EX1; now left).
assert (ShY : surv hY) by (apply InY_ne; rewrite EY1; now left).
induction R as [x | x z y Hxz R IH].
- repeat split; intros; [apply rt_refl | subst; tauto | subst; tauto].
- destruct (IH Sy) as [IH1 [IH2 IH3]].
  repeat split.
  + intro Sx. destruct (eq_dline_dec z l) as [-> | Nzl]; [| destruct (eq_dline_dec z r) as [-> | Nzr]].
    * eapply rt_trans; [apply rt_step, (S_toL x Sx Hxz hY Y1 X2 tX EY1 EX2) | apply IH2; reflexivity].
    * eapply rt_trans; [apply rt_step, (S_toR x Sx Hxz hX X1 Y2 tY EX1 EY2) | apply IH3; reflexivity].
    * eapply rt_trans; [apply rt_step; exact (S_same x z Sx (conj Nzl Nzr) Hxz) | apply IH1; exact (conj Nzl Nzr)].
  + intro Ex; subst x. rewrite <- (D_l z hY Y1 EY1 Hxz). apply IH1. rewrite (D_l z hY Y1 EY1 Hxz); exact ShY.
  + intro Ex; subst x. rewrite <- (D_r z hX X1 EX1 Hxz). apply IH1. rewrite (D_r z hX X1 EX1 Hxz); exact ShX.
Qed.

Lemma adjX_closed (u v : Line) : adj X u v -> snd u = fst v.
Proof.
intro H; apply (mo_closed _ _ _ M c1 u v Hc1), cyc1, cyc_next_adj.
destruct H as [a [b E]]; exists (l :: a), b; rewrite E; reflexivity.
Qed.
Lemma adjY_closed (u v : Line) : adj Y u v -> snd u = fst v.
Proof.
intro H; apply (mo_closed _ _ _ M c2 u v Hc2), cyc2, cyc_next_adj.
destruct H as [a [b E]]; exists (r :: a), b; rewrite E; reflexivity.
Qed.

Lemma surv_in_L' (x : Line) : In x X \/ In x Y -> In x L' \/ In (reverse x) L'.
Proof.
intros [H | H]; apply LIn_cases.
- destruct (InX_ne x H); exact (Surv_c c1 x Hc1 (InX x H) H0 H1).
- destruct (InY_ne x H); exact (Surv_c c2 x Hc2 (InY x H) H0 H1).
Qed.

Lemma X_walk : gconn L' (snd l) (fst l).
Proof.
destruct X_ends as [hX [X1 [X2 [tX [EX1 [EX2 [Eh Et]]]]]]].
assert (W := walk_adj hX X1 ltac:(rewrite <- EX1; exact adjX_closed)).
rewrite <- EX1 in W.
assert (El : last X hX = tX) by (rewrite EX2; apply last_last).
rewrite El, Et, <- Eh in W.
apply (walk_gconn _ _ _ X); [intros d Hd; apply surv_in_L'; now left | exact W].
Qed.

Theorem delete_ok : MapOK P L' C'.
Proof.
destruct X_ends as [hX [X1 [X2 [tX [EX1 [EX2 [EhX EtX]]]]]]].
destruct Y_ends as [hY [Y1 [Y2 [tY [EY1 [EY2 [EhY EtY]]]]]]].
assert (InhX : In hX X) by (rewrite EX1; now left).
assert (IntX : In tX X) by (rewrite EX2; apply in_or_app; right; now left).
constructor.
- intros p x Hx Hp; apply (mo_LP _ _ _ M p x); [exact (proj1 (in_remove _ _ _ _ Hx)) | exact Hp].
- intros p Hp; destruct (mo_PL _ _ _ M p Hp) as [l0 [Hl0 Hpl]].
  destruct (eq_dline_dec l0 l) as [-> | N0]; [| exists l0; split; [apply in_in_remove; auto | exact Hpl]].
  destruct Hpl as [Ep | Ep].
  + destruct (surv_in_L' tX (or_introl IntX)) as [H | H]; [exists tX | exists (reverse tX)]; split; auto;
      destruct tX; unfold InPL, reverse in *; simpl in *; [right | left]; congruence.
  + destruct (surv_in_L' hX (or_introl InhX)) as [H | H]; [exists hX | exists (reverse hX)]; split; auto;
      destruct hX; unfold InPL, reverse in *; simpl in *; [left | right]; congruence.
- intros d Hd; destruct (L'_not_lr d Hd) as [N1 N2].
  destruct (mo_dart _ _ _ M d (L'_sub d Hd)) as [c [Hc Hdc]].
  destruct (ldec c c1) as [-> | Nc1]; [| destruct (ldec c c2) as [-> | Nc2]].
  + destruct (Inc1 d Hdc) as [E | H]; [contradiction | exists m; split; [exact in_C'_m | apply in_or_app; now left]].
  + destruct (Inc2 d Hdc) as [E | H]; [contradiction | exists m; split; [exact in_C'_m | apply in_or_app; now right]].
  + exists c; split; [apply in_C'_rest; auto | exact Hdc].
- intros c d Hc Hd; destruct (C'_cases c Hc) as [-> | [HcC [N1 N2]]].
  + apply LIn_iff', surv_in_L', in_app_or, Hd.
  + apply (Surv_c c d HcC Hd); intro E; subst d.
    * apply N1, (circ_of l c HcC Hd l_in_c1).
    * apply N2, (circ_of2 r c HcC Hd r_in_c2).
- intros c c' d Hc Hc' Hd Hd'.
  destruct (C'_cases c Hc) as [-> | [HcC [N1 N2]]], (C'_cases c' Hc') as [-> | [HcC' [N1' N2']]]; auto.
  + exfalso; apply in_app_or in Hd; destruct Hd as [H | H].
    * apply N1', (circ_of d c' HcC' Hd' (InX d H)).
    * apply N2', (circ_of2 d c' HcC' Hd' (InY d H)).
  + exfalso; apply in_app_or in Hd'; destruct Hd' as [H | H].
    * apply N1, (circ_of d c HcC Hd (InX d H)).
    * apply N2, (circ_of2 d c HcC Hd (InY d H)).
  + exact (mo_uniq _ _ _ M c c' d HcC HcC' Hd Hd').
- intros c Hc; destruct (C'_cases c Hc) as [-> | [HcC _]]; [| exact (mo_nodupc _ _ _ M c HcC)].
  assert (N1 := ND1); assert (N2 := ND2); inversion N1; inversion N2; subst.
  apply NoDup_app'; auto. intros x Hx Hy; apply Ne.
  exact (mo_uniq _ _ _ M c1 c2 x Hc1 Hc2 (InX x Hx) (InY x Hy)).
- intros c Hc; destruct (C'_cases c Hc) as [-> | [HcC _]]; [| exact (mo_len _ _ _ M c HcC)].
  rewrite length_app, EX1, EY1; simpl; lia.
- intros c d d' Hc Hn; destruct (C'_cases c Hc) as [-> | [HcC _]]; [| exact (mo_closed _ _ _ M c d d' HcC Hn)].
  apply cyc_next_app_inv in Hn.
  destruct Hn as [H | [H | [[a [b [Ea Eb]]] | [[a [b [Ea Eb]]] | [[E _] | [E _]]]]]].
  + exact (adjX_closed d d' H).
  + exact (adjY_closed d d' H).
  + rewrite EX2 in Ea; apply app_inj_tail in Ea; destruct Ea as [_ <-].
    rewrite EY1 in Eb; injection Eb as <- _. rewrite EtX, <- EhY; unfold reverse; reflexivity.
  + rewrite EY2 in Ea; apply app_inj_tail in Ea; destruct Ea as [_ <-].
    rewrite EX1 in Eb; injection Eb as <- _. rewrite EtY, <- EhX; unfold reverse; reflexivity.
  + exfalso; apply Xne, E.
  + exfalso; apply Yne, E.
- exact (mo_NoDupP _ _ _ M).
- apply NoDup_remove_gen, (mo_NoDupL _ _ _ M).
- intros x y Hx Hy E; apply (mo_ulL _ _ _ M); [exact (proj1 (in_remove _ _ _ _ Hx)) | exact (proj1 (in_remove _ _ _ _ Hy)) | exact E].
- constructor.
  + intro H; apply in_remove in H; destruct H as [H N2]; apply in_remove in H; destruct H as [H N1].
    apply N1; apply (circ_of hX _ H); [apply in_or_app; now left | exact (InX hX InhX)].
  + apply NoDup_remove_gen, NoDup_remove_gen, (mo_NoDupC _ _ _ M).
- intros x Hx; apply (mo_noloop _ _ _ M), (proj1 (in_remove _ _ _ _ Hx)).
- intros p d d' Hp [Hd HdL] [Hd' HdL'].
  assert (R := mo_vertex _ _ _ M p d d' Hp (conj Hd (L'_sub d HdL)) (conj Hd' (L'_sub d' HdL'))).
  apply clos_rt_rt1n in R.
  exact (proj1 (reach_transfer d d' R (L'_not_lr d' HdL') hX X1 X2 tX hY Y1 Y2 tY EX1 EX2 EY1 EY2) (L'_not_lr d HdL)).
- intros p q Hp Hq; assert (G := mo_conn _ _ _ M p q Hp Hq); clear Hp Hq.
  induction G as [p | p q z He G IH]; [constructor |].
  destruct (eq_dline_dec (p, q) l) as [El | Nl]; [| destruct (eq_dline_dec (q, p) l) as [El | Nl']].
  + eapply gconn_trans; [| apply IH].
    assert (W := X_walk); rewrite <- El in W; simpl in W. apply gconn_sym; exact W.
  + eapply gconn_trans; [| apply IH]. assert (W := X_walk); rewrite <- El in W; simpl in W; exact W.
  + eapply g_step; [| apply IH]. destruct He as [He | He]; [left | right]; apply in_in_remove; auto.
Qed.

Lemma delete_lengths : S (length L') = length L /\ S (length C') = length C.
Proof.
split; [apply remove_length_in; [exact (mo_NoDupL _ _ _ M) | exact Hl] |].
unfold C'; simpl.
rewrite (remove_length_in ldec c2 _ (NoDup_remove_gen _ _ _ (mo_NoDupC _ _ _ M)) (in_in_remove _ _ (not_eq_sym Ne) Hc2)).
apply remove_length_in; [exact (mo_NoDupC _ _ _ M) | exact Hc1].
Qed.

End Delete.

(** ** 本体 *)

From Stdlib Require Import Arith Wf_nat.

Lemma separating_dec (P : list Point) (L : list Line) (C : list Circuit) :
  MapOK P L C ->
  (exists l c1 c2, In l L /\ In c1 C /\ In c2 C /\ c1 <> c2 /\ In l c1 /\ In (reverse l) c2) \/
  (forall d c1 c2, In c1 C -> In c2 C -> In d c1 -> In (reverse d) c2 -> c1 = c2).
Proof.
intro M.
assert (Dec : forall l, In l L -> (exists c1 c2, In c1 C /\ In c2 C /\ c1 <> c2 /\ In l c1 /\ In (reverse l) c2) \/
   (forall c1 c2, In c1 C -> In c2 C -> In l c1 -> In (reverse l) c2 -> c1 = c2)).
{ intros l Hl.
  destruct (mo_dart _ _ _ M l (In_LIn _ _ Hl)) as [c1 [H1 I1]].
  destruct (mo_dart _ _ _ M (reverse l) (LIn_reverse _ _ (In_LIn _ _ Hl))) as [c2 [H2 I2]].
  destruct (list_eq_dec eq_dline_dec c1 c2) as [<- | N].
  - right; intros a b Ha Hb Ia Ib.
    rewrite (mo_uniq _ _ _ M a c1 l Ha H1 Ia I1), (mo_uniq _ _ _ M b c1 (reverse l) Hb H1 Ib I2); reflexivity.
  - left; exists c1, c2; tauto. }
assert (G : (exists l, In l L /\ exists c1 c2, In c1 C /\ In c2 C /\ c1 <> c2 /\ In l c1 /\ In (reverse l) c2) \/
            (forall l, In l L -> forall c1 c2, In c1 C -> In c2 C -> In l c1 -> In (reverse l) c2 -> c1 = c2)).
{ clear M. induction L as [| l L IH]; [right; intros _ [] |].
  destruct (Dec l (or_introl eq_refl)) as [H | H].
  - left; exists l; split; [now left | exact H].
  - destruct IH as [[l' [Hl' H']] | H'].
    + intros; apply Dec; now right.
    + left; exists l'; split; [now right | exact H'].
    + right; intros l' [<- | Hl']; [exact H | exact (H' l' Hl')]. }
destruct G as [[l [Hl [c1 [c2 H]]]] | G]; [left; exists l, c1, c2; tauto | right].
intros d c1 c2 H1 H2 I1 I2.
assert (Hd : LIn d L) by exact (mo_CL _ _ _ M c1 d H1 I1).
apply LIn_cases in Hd; destruct Hd as [Hd | Hd]; [exact (G d Hd c1 c2 H1 H2 I1 I2) |].
symmetry; apply (G (reverse d) Hd c2 c1 H2 H1 I2); rewrite reverse_reverse'; exact I1.
Qed.

Theorem map_euler_n (n : nat) : forall P L C, length L = n -> MapOK P L C ->
  length P + length C <= length L + 2.
Proof.
induction n as [n IH] using lt_wf_ind; intros P L C Hn M.
destruct (separating_dec P L C M) as [[l [c1 [c2 [Hl [H1 [H2 [Ne [I1 I2]]]]]]]] | Same].
- destruct (in_split l c1 I1) as [A1 [B1 E1]], (in_split (reverse l) c2 I2) as [A2 [B2 E2]].
  assert (M' := delete_ok P L C c1 c2 l A1 B1 A2 B2 M Hl H1 H2 Ne E1 E2).
  destruct (delete_lengths P L C c1 c2 l A1 B1 A2 B2 M Hl H1 H2 Ne) as [EL EC].
  assert (IH' := IH (length (L' L l)) ltac:(lia) P (L' L l) _ eq_refl M').
  rewrite <- EL, <- EC, Nat.add_succ_r; simpl; apply le_n_S; exact IH'.
- assert (HC := single_face P L C M Same).
  assert (HP := connected_edges Nat.eq_dec L P (mo_NoDupP _ _ _ M)
     (fun e He => conj (mo_LP _ _ _ M _ e He (or_introl eq_refl)) (mo_LP _ _ _ M _ e He (or_intror eq_refl)))
     (mo_conn _ _ _ M)).
  assert (HP' : length P <= S (length L)) by exact HP.
  lia.
Qed.

Theorem map_euler (P : list Point) (L : list Line) (C : list Circuit) :
  MapOK P L C -> length P + length C <= length L + 2.
Proof. intro M; exact (map_euler_n (length L) P L C eq_refl M). Qed.

(** ** 連結性を除いた地図の条件 *)

Record PreMap (P : list Point) (L : list Line) (C : list Circuit) : Prop := {
  pm_LP : forall p l, In l L -> InPL p l -> In p P;
  pm_PL : forall p, In p P -> exists l, In l L /\ InPL p l;
  pm_dart : forall d, LIn d L -> exists c, In c C /\ In d c;
  pm_CL : forall c d, In c C -> In d c -> LIn d L;
  pm_uniq : forall c1 c2 d, In c1 C -> In c2 C -> In d c1 -> In d c2 -> c1 = c2;
  pm_nodupc : forall c, In c C -> NoDup c;
  pm_len : forall c, In c C -> 2 <= length c;
  pm_closed : forall c d d', In c C -> cyc_next c d d' -> snd d = fst d';
  pm_NoDupP : NoDup P;
  pm_NoDupL : NoDup L;
  pm_ulL : forall l1 l2, In l1 L -> In l2 L -> eq_ul l1 l2 -> l1 = l2;
  pm_NoDupC : NoDup C;
  pm_noloop : forall l, In l L -> fst l <> snd l;
  pm_vertex : PLCAvertex P L C
}.

Lemma pre_of_map (P : list Point) (L : list Line) (C : list Circuit) : MapOK P L C -> PreMap P L C.
Proof. intro M; destruct M; constructor; assumption. Qed.

Lemma map_of_pre (P : list Point) (L : list Line) (C : list Circuit) : PreMap P L C -> gconnected P L -> MapOK P L C.
Proof. intros M Hc; destruct M; constructor; assumption. Qed.
