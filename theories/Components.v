(** * 連結成分への分割と、euler からわかる形（B の段階 2）

    平面性条件の constraints・consistency・vertex・connected のもとで、
    - Line でつながった Point の連結成分ごとに、成分の Point・Line・Circuit が地図の条件 [MapOK] を満たし、
      [map_euler] から |P_K| + |C_K| ≤ |L_K| + 2。和をとって |P| + |C| ≤ |L| + 2k（k は成分の数）。
    - 成分と Area を頂点、outermost 以外の Circuit を「その成分とその Area を結ぶ辺」とするグラフ H は
      connected から連結で、[connected_edges] から k + |A| ≤ |C|。
    - 2 つを合わせると、つねに |P| + 2|A| ≤ |L| + |C|（[PLCA_euler_le]）。
    - euler（等号）が成り立つなら、k + |A| = |C|（H は木）で、各成分で等号（球面）になる（[euler_tight]）。

    成分は代表元で表す：[rep p] は P の中で p と Line でつながる最初の Point。 *)

From Stdlib Require Import List Arith Lia Relations.
From PLCA Require Import EqIn Rotate SetRemove PLCAobject PLCAtrail PLCAconstraints PLCAconsistency.
From PLCA Require Import PLCAvertex IPLCAvertex PLCAplanar Graph MapEuler.
Import ListNotations.

(** ** 一般的な補題 *)

(** set_remove で書いた「重複なし」から NoDup *)
Lemma distinct_NoDup {X : Type} (dec : forall x y : X, {x = y} + {x <> y}) (K : list X) :
  (forall x, In x K -> ~ In x (set_remove dec x K)) -> NoDup K.
Proof.
induction K as [| x K IH]; intro H; constructor.
- intro Hx; apply (H x (or_introl eq_refl)); simpl.
  destruct (dec x x) as [_ | N]; [exact Hx | congruence].
- apply IH; intros y Hy Hy'.
  assert (Nx : x <> y).
  { intro E; subst y; apply (H x (or_introl eq_refl)); simpl.
    destruct (dec x x) as [_ | N]; [exact Hy | congruence]. }
  apply (H y (or_intror Hy)); simpl.
  destruct (dec y x) as [E | _]; [congruence | right; exact Hy'].
Qed.

Lemma In_set_remove_neq {X : Type} (dec : forall x y : X, {x = y} + {x <> y}) (x y : X) (K : list X) :
  x <> y -> In y K -> In y (set_remove dec x K).
Proof.
intros N; induction K as [| z K IH]; simpl; [tauto |].
destruct (dec x z) as [<- | _]; intros [E | H]; subst; auto.
- congruence.
- left; reflexivity.
- right; auto.
Qed.

Lemma In_LIn_eq_ul (x y : Line) (K : list Line) : In y K -> eq_ul x y -> LIn x K.
Proof. induction K as [| z K IH]; simpl; [tauto |]; intros [<- | H] E; [left; exact E | right; auto]. Qed.

Lemma NoDup_app_gen {X : Type} (K M : list X) :
  NoDup K -> NoDup M -> (forall x, In x K -> ~ In x M) -> NoDup (K ++ M).
Proof.
induction 1 as [| a K Ha Hnd IH]; intros HM Hd; simpl; [exact HM |].
constructor; [| apply IH; auto; intros; apply Hd; now right].
intro H; apply in_app_or in H; destruct H; [contradiction | exact (Hd a (or_introl eq_refl) H)].
Qed.

Lemma NoDup_map_inj {X Y : Type} (f : X -> Y) (K : list X) :
  (forall x y, f x = f y -> x = y) -> NoDup K -> NoDup (map f K).
Proof.
intros Inj; induction 1 as [| a K Ha Hnd IH]; simpl; constructor; [| exact IH].
intro H; apply in_map_iff in H; destruct H as [b [E Hb]]; apply Inj in E; subst; contradiction.
Qed.

(** 和の補題 *)
Definition lsum (R : list nat) (f : nat -> nat) : nat := list_sum (map f R).

Lemma lsum_ext (R : list nat) (f g : nat -> nat) : (forall r, f r = g r) -> lsum R f = lsum R g.
Proof. intro H; unfold lsum; f_equal; apply map_ext, H. Qed.

Lemma lsum_plus (R : list nat) (f g : nat -> nat) : lsum R (fun r => f r + g r) = lsum R f + lsum R g.
Proof. unfold lsum; induction R as [| r R IH]; simpl; [reflexivity | rewrite IH; lia]. Qed.

Lemma lsum_const (R : list nat) (k : nat) : lsum R (fun _ => k) = k * length R.
Proof. unfold lsum; induction R as [| r R IH]; simpl; [lia | rewrite IH; lia]. Qed.

Lemma lsum_le (R : list nat) (f g : nat -> nat) : (forall r, In r R -> f r <= g r) -> lsum R f <= lsum R g.
Proof.
unfold lsum; induction R as [| r R IH]; intro H; simpl; [lia |].
assert (f r <= g r) by (apply H; now left). assert (list_sum (map f R) <= list_sum (map g R)) by (apply IH; intros; apply H; now right). lia.
Qed.

Lemma lsum_le_eq (R : list nat) (f g : nat -> nat) :
  (forall r, In r R -> f r <= g r) -> lsum R f = lsum R g -> forall r, In r R -> f r = g r.
Proof.
unfold lsum; induction R as [| r R IH]; intros H E r0 Hr0; simpl in *; [contradiction |].
assert (f r <= g r) by (apply H; now left).
assert (list_sum (map f R) <= list_sum (map g R)) by (apply lsum_le; intros; apply H; now right).
destruct Hr0 as [<- | Hr0]; [lia |].
apply IH; [intros; apply H; now right | lia | exact Hr0].
Qed.

Lemma lsum_indicator (R : list nat) (y : nat) :
  NoDup R -> In y R -> lsum R (fun r => if Nat.eqb y r then 1 else 0) = 1.
Proof.
unfold lsum; induction 1 as [| r R Hr Hnd IH]; intro Hy; simpl; [contradiction |].
destruct (Nat.eqb y r) eqn:E.
- apply Nat.eqb_eq in E; subst r.
  assert (Z : forall R, ~ In y R -> list_sum (map (fun r => if Nat.eqb y r then 1 else 0) R) = 0).
  { clear; induction R as [| r R IH]; intro H; simpl; [reflexivity |].
    destruct (Nat.eqb y r) eqn:E; [apply Nat.eqb_eq in E; subst; exfalso; apply H; now left |].
    rewrite IH; [reflexivity | intro; apply H; now right]. }
  rewrite Z; auto.
- apply Nat.eqb_neq in E; destruct Hy as [Hy | Hy]; [congruence |]. rewrite IH; auto.
Qed.

Lemma lsum_filter {X : Type} (f : X -> nat) (R : list nat) (K : list X) :
  NoDup R -> (forall x, In x K -> In (f x) R) ->
  lsum R (fun r => length (filter (fun x => Nat.eqb (f x) r) K)) = length K.
Proof.
intros Hnd; induction K as [| x K IH]; intro HK.
- unfold lsum; simpl; clear; induction R; simpl; auto.
- simpl.
  rewrite (lsum_ext R _ (fun r => (if Nat.eqb (f x) r then 1 else 0) + length (filter (fun x0 => Nat.eqb (f x0) r) K)))
    by (intro r; destruct (Nat.eqb (f x) r); reflexivity).
  rewrite lsum_plus, lsum_indicator, IH; auto.
  + intros; apply HK; now right.
  + apply HK; now left.
Qed.

(** ** PLCA の連結成分 *)

Section Components.

Variables (P : list Point) (L : list Line) (C : list Circuit) (A : list Area) (o : Circuit).

Hypothesis CT : PLCAconstraints L C A o.
Hypothesis CS : PLCAconsistency P L C A o.
Hypothesis VX : PLCAvertex P L C.
Hypothesis CN : PLCAconnected P L C A.

Ltac getCS := destruct CS as (PL & LP & LC & CL & CA & AC & O1 & O2 & CC & AA & DP & DL & DC & DA).
Ltac getCT := destruct CT as (LT & CTc & AT & OT).

(** Line の両端はつながっている *)
Lemma line_conn (d : Line) : LIn d L -> gconn L (fst d) (snd d).
Proof.
intro H; apply LIn_cases in H; destruct H as [H | H].
- apply (g_step _ _ (snd d)); [left; destruct d; exact H | constructor].
- apply (g_step _ _ (snd d)); [right; destruct d; exact H | constructor].
Qed.

(** *** 代表元 *)

Fixpoint first_conn (Q : list Point) (p : Point) : Point :=
  match Q with
  | [] => p
  | q :: Q' => if gconn_dec Nat.eq_dec L p q then q else first_conn Q' p
  end.

Lemma first_conn_spec (Q : list Point) (p : Point) :
  (exists q, In q Q /\ gconn L p q) -> In (first_conn Q p) Q /\ gconn L p (first_conn Q p).
Proof.
induction Q as [| q Q IH]; intros [x [Hx G]]; simpl; [contradiction |].
destruct (gconn_dec Nat.eq_dec L p q) as [Y | N]; [split; [now left | exact Y] |].
destruct Hx as [<- | Hx]; [contradiction |].
destruct IH as [H1 H2]; [exists x; tauto | split; [now right | exact H2]].
Qed.

Lemma first_conn_eq (Q : list Point) (p p' : Point) :
  (exists q, In q Q /\ gconn L p q) ->
  (forall q, gconn L p q <-> gconn L p' q) -> first_conn Q p = first_conn Q p'.
Proof.
intros Ex H; induction Q as [| q Q IH]; simpl; [destruct Ex as [? [[] _]] |].
destruct (gconn_dec Nat.eq_dec L p q) as [Y | N], (gconn_dec Nat.eq_dec L p' q) as [Y' | N']; auto.
- exfalso; apply N', H, Y.
- exfalso; apply N, H, Y'.
- apply IH; destruct Ex as [x [[<- | Hx] G]]; [contradiction | exists x; tauto].
Qed.

Definition rep (p : Point) : Point := first_conn P p.

Lemma rep_spec (p : Point) : In p P -> In (rep p) P /\ gconn L p (rep p).
Proof. intro H; apply first_conn_spec; exists p; split; [exact H | constructor]. Qed.

Lemma rep_eq (p p' : Point) : In p P -> gconn L p p' -> rep p = rep p'.
Proof.
intros H G; apply first_conn_eq; [exists p; split; [exact H | constructor] |].
intro q; split; intro G'.
- exact (gconn_trans _ _ _ _ (gconn_sym _ _ _ G) G').
- exact (gconn_trans _ _ _ _ G G').
Qed.

Lemma rep_conn (p p' : Point) : In p P -> In p' P -> rep p = rep p' -> gconn L p p'.
Proof.
intros H H' E; destruct (rep_spec p H) as [_ G], (rep_spec p' H') as [_ G'].
rewrite E in G; exact (gconn_trans _ _ _ _ G (gconn_sym _ _ _ G')).
Qed.

(** *** Line と Circuit の点は同じ成分にある *)

Lemma pt_in (l : Line) : LIn l L -> In (fst l) P /\ In (snd l) P.
Proof.
getCS; intro H; apply LIn_cases in H; destruct H as [H | H].
- split; apply (LP _ l H); unfold InPL; tauto.
- split; apply (LP _ (reverse l) H); destruct l; unfold InPL, reverse; simpl; tauto.
Qed.

Lemma line_rep (l : Line) : LIn l L -> rep (snd l) = rep (fst l).
Proof. intro H; symmetry; apply rep_eq; [apply pt_in, H | apply line_conn, H]. Qed.

Definition cpt (c : Circuit) : Point := fst (hd (0, 0) c).

Lemma circ_trail (c : Circuit) : In c C -> exists x pl, trail x x pl c /\ 3 <= length c.
Proof. getCT; intro H; destruct (CTc c H) as [[x [pl T]] Len]; exists x, pl; tauto. Qed.

Lemma trail_conn (x y : Point) (pl : list Point) (ll : list Line) :
  trail x y pl ll -> (forall d, In d ll -> LIn d L) ->
  forall d, In d ll -> gconn L x (fst d) /\ gconn L x (snd d).
Proof.
induction 1 as [p | p1 p2 p3 pl ll T IH N NL]; intros HL d Hd; [destruct Hd |].
assert (E : gconn L p3 p2) by exact (line_conn (p3, p2) (HL _ (or_introl eq_refl))).
destruct Hd as [<- | Hd]; [split; [constructor | exact E] |].
destruct (IH (fun d H => HL d (or_intror H)) d Hd) as [G1 G2].
split; eapply gconn_trans; eassumption.
Qed.

Lemma circ_lines (c : Circuit) : In c C -> forall d, In d c -> LIn d L.
Proof. getCS; intros H d Hd; exact (CL d c H Hd). Qed.

Lemma cpt_in (c : Circuit) : In c C -> In (cpt c) P.
Proof.
intro H; destruct (circ_trail c H) as [x [pl [T Len]]].
destruct c as [| h c]; [simpl in Len; lia |].
apply (pt_in h (circ_lines _ H h (or_introl eq_refl))).
Qed.

Lemma circ_rep (c : Circuit) (d : Line) : In c C -> In d c ->
  rep (fst d) = rep (cpt c) /\ rep (snd d) = rep (cpt c).
Proof.
intros H Hd; destruct (circ_trail c H) as [x [pl [T Len]]].
destruct c as [| h c']; [destruct Hd |].
assert (Ex : cpt (h :: c') = x) by (unfold cpt; simpl; exact (trail_first T)).
rewrite Ex. assert (Hx : In x P) by (rewrite <- Ex; apply cpt_in, H).
destruct (trail_conn _ _ _ _ T (circ_lines _ H) d Hd) as [G1 G2].
split; symmetry; apply rep_eq; assumption.
Qed.

(** *** 成分 *)

Definition Pr (r : Point) : list Point := filter (fun p => Nat.eqb (rep p) r) P.
Definition Lr (r : Point) : list Line := filter (fun l => Nat.eqb (rep (fst l)) r) L.
Definition Cr (r : Point) : list Circuit := filter (fun c => Nat.eqb (rep (cpt c)) r) C.
Definition R : list Point := nodup Nat.eq_dec (map rep P).

Lemma In_Pr (r p : Point) : In p (Pr r) <-> In p P /\ rep p = r.
Proof. unfold Pr; rewrite filter_In, Nat.eqb_eq; tauto. Qed.
Lemma In_Lr (r : Point) (l : Line) : In l (Lr r) <-> In l L /\ rep (fst l) = r.
Proof. unfold Lr; rewrite filter_In, Nat.eqb_eq; tauto. Qed.
Lemma In_Cr (r : Point) (c : Circuit) : In c (Cr r) <-> In c C /\ rep (cpt c) = r.
Proof. unfold Cr; rewrite filter_In, Nat.eqb_eq; tauto. Qed.

Lemma LIn_Lr (r : Point) (d : Line) : LIn d (Lr r) <-> LIn d L /\ rep (fst d) = r.
Proof.
split.
- intro H; apply LIn_cases in H; destruct H as [H | H]; apply In_Lr in H; destruct H as [H E].
  + split; [apply In_LIn, H | exact E].
  + assert (HL : LIn d L) by (apply In_LIn_rev, H).
    split; [exact HL |]. rewrite <- (line_rep d HL); destruct d; exact E.
- intros [H E]; assert (H' := H); apply LIn_cases in H'; destruct H' as [H' | H'].
  + apply In_LIn, In_Lr; tauto.
  + apply In_LIn_rev, In_Lr; split; [exact H' |].
    rewrite <- E, <- (line_rep d H); destruct d; reflexivity.
Qed.

Lemma NoDup_P : NoDup P.
Proof. getCS; apply (distinct_NoDup eq_point_dec), DP. Qed.

Lemma NoDup_L : NoDup L.
Proof. getCS; apply (distinct_NoDup eq_dline_dec); intros x H H'; apply (DL x H), In_LIn, H'. Qed.

Lemma ul_L (l1 l2 : Line) : In l1 L -> In l2 L -> eq_ul l1 l2 -> l1 = l2.
Proof.
getCS; intros H1 H2 E; destruct (eq_dline_dec l1 l2) as [| N]; [assumption |].
exfalso; apply (DL l1 H1), (In_LIn_eq_ul l1 l2); [apply In_set_remove_neq; assumption | exact E].
Qed.

Lemma NoDup_C : NoDup C.
Proof.
getCS; apply (distinct_NoDup eq_listline_dec); intros x H H'; apply (DC x H).
apply (In_EqIn Rot rotSame x _ H').
Qed.

Lemma NoDup_A : NoDup A.
Proof.
getCS; apply (distinct_NoDup eq_listcircuit_dec); intros x H H'; apply (DA x H).
apply (In_EqIn eq_area eq_area_refl x _ H').
Qed.

(** 閉じた trail では、続く 2 本の Line はつながっている *)
Lemma trail_adj (x y : Point) (pl : list Point) (ll : list Line) :
  trail x y pl ll -> forall a b d d', ll = a ++ d :: d' :: b -> snd d = fst d'.
Proof.
induction 1 as [p | p1 p2 p3 pl ll T IH N NL]; intros a b d d' E; [destruct a; discriminate |].
destruct a as [| h a]; simpl in E; injection E as E1 E2.
- subst d ll; simpl; symmetry; exact (trail_first T).
- exact (IH a b d d' E2).
Qed.

Lemma circ_closed (c : Circuit) (d d' : Line) : In c C -> cyc_next c d d' -> snd d = fst d'.
Proof.
intros H Nx; destruct (circ_trail c H) as [x [pl [T Len]]].
destruct Nx as [[a [b E]] | [l E]]; [exact (trail_adj _ _ _ _ T a b d d' E) |].
subst c; rewrite (trail_first T).
rewrite app_comm_cons in T; exact (trail_last T).
Qed.

Lemma next_around_rep (d d' : Line) : next_around C d d' ->
  exists c, In c C /\ cyc_next c (reverse d) d' /\ rep (fst d) = rep (cpt c) /\ rep (fst d') = rep (cpt c).
Proof.
intros [c [H Nx]]; exists c; split; [exact H | split; [exact Nx |]].
destruct (cyc_next_in _ _ _ Nx) as [I1 I2].
split; [| exact (proj1 (circ_rep c d' H I2))].
destruct d as [a b]; exact (proj2 (circ_rep c (b, a) H I1)).
Qed.

Theorem component_ok (r : Point) : MapOK (Pr r) (Lr r) (Cr r).
Proof.
assert (CS' := CS); getCT; destruct CS' as (PL & LP & LC & CL & CA & AC & O1 & O2 & CC & AA & DP & DL & DC & DA).
constructor.
- intros p l Hl Hp; apply In_Lr in Hl; destruct Hl as [Hl E]; apply In_Pr; split; [exact (LP p l Hl Hp) |].
  destruct Hp as [<- | <-]; [exact E | rewrite (line_rep l (In_LIn _ _ Hl)); exact E].
- intros p Hp; apply In_Pr in Hp; destruct Hp as [Hp E].
  destruct (PL p Hp) as [l [Hl Hpl]]; exists l; split; [| exact Hpl].
  apply In_Lr; split; [exact Hl |].
  destruct Hpl as [<- | <-]; [exact E | rewrite <- (line_rep l (In_LIn _ _ Hl)); exact E].
- intros d Hd; apply LIn_Lr in Hd; destruct Hd as [Hd E].
  destruct (LC d Hd) as [c [Ic Hc]]; exists c; split; [| exact Ic].
  apply In_Cr; split; [exact Hc | rewrite <- E; symmetry; exact (proj1 (circ_rep c d Hc Ic))].
- intros c d Hc Hd; apply In_Cr in Hc; destruct Hc as [Hc E].
  apply LIn_Lr; split; [exact (CL d c Hc Hd) | rewrite <- E; exact (proj1 (circ_rep c d Hc Hd))].
- intros c1 c2 d H1 H2; apply In_Cr in H1, H2; apply CC; tauto.
- intros c Hc; apply In_Cr in Hc; destruct (circ_trail c (proj1 Hc)) as [x [pl [T _]]]; exact (trail_NoDup T).
- intros c Hc; apply In_Cr in Hc; destruct (circ_trail c (proj1 Hc)) as [x [pl [_ Len]]]; lia.
- intros c d d' Hc Nx; apply In_Cr in Hc; exact (circ_closed c d d' (proj1 Hc) Nx).
- apply NoDup_filter, NoDup_P.
- apply NoDup_filter, NoDup_L.
- intros l1 l2 H1 H2; apply In_Lr in H1, H2; apply ul_L; tauto.
- apply NoDup_filter, NoDup_C.
- intros l Hl; apply In_Lr in Hl; exact (LT l (proj1 Hl)).
- (* 頂点条件：p のまわりをたどっても成分の外へは出ない *)
  intros p d d' Hp [Ed Hd] [Ed' Hd'].
  apply In_Pr in Hp; apply LIn_Lr in Hd, Hd'.
  assert (Gd := VX p d d' (proj1 Hp) (conj Ed (proj1 Hd)) (conj Ed' (proj1 Hd'))).
  assert (Inv : rep (fst d) = r) by (rewrite Ed; exact (proj2 Hp)).
  clear Ed Hd Ed' Hd' Hp. apply clos_rt_rt1n in Gd.
  induction Gd as [x | x y z S G IH]; [apply rt_refl |].
  destruct (next_around_rep x y S) as [c [Hc [Nx [E1 E2]]]].
  apply (rt_trans _ _ _ y); [apply rt_step; exists c; split; [apply In_Cr; split; [exact Hc | congruence] | exact Nx] |].
  apply IH; congruence.
- (* 連結 *)
  intros p q Hp Hq; apply In_Pr in Hp, Hq.
  destruct Hp as [Hp Ep], Hq as [Hq Eq].
  assert (G := rep_conn p q Hp Hq ltac:(congruence)).
  clear Hq Eq. revert Hp Ep.
  induction G as [p | p q' s Hedge G IH]; intros Hp Ep; [constructor |].
  assert (HeL : LIn (p, q') L) by (destruct Hedge as [H | H]; [apply In_LIn, H | apply In_LIn_rev, H]).
  assert (Eq : rep q' = rep p) by exact (line_rep (p, q') HeL).
  apply (g_step _ _ q'); [| apply IH; [exact (proj2 (pt_in _ HeL)) | congruence]].
  destruct Hedge as [H | H]; [left | right]; apply In_Lr; split; try exact H; simpl; congruence.
Qed.

(** *** 成分ごとの和 *)

Lemma NoDup_R : NoDup R.
Proof. apply NoDup_nodup. Qed.

Lemma In_R (p : Point) : In p P -> In (rep p) R.
Proof. intro H; unfold R; apply nodup_In, in_map, H. Qed.

Lemma In_R_inv (r : Point) : In r R -> exists p, In p P /\ r = rep p.
Proof. unfold R; rewrite nodup_In, in_map_iff; intros [p [E H]]; exists p; auto. Qed.

Theorem sum_components : length P + length C <= length L + 2 * length R.
Proof.
assert (EP : lsum R (fun r => length (Pr r)) = length P)
  by (apply (lsum_filter rep); [exact NoDup_R | intros; apply In_R; assumption]).
assert (EL : lsum R (fun r => length (Lr r)) = length L).
{ apply (lsum_filter (fun l => rep (fst l))); [exact NoDup_R |].
  intros l Hl; apply In_R, (pt_in l (In_LIn _ _ Hl)). }
assert (EC : lsum R (fun r => length (Cr r)) = length C)
  by (apply (lsum_filter (fun c => rep (cpt c))); [exact NoDup_R | intros; apply In_R, cpt_in; assumption]).
assert (Le : lsum R (fun r => length (Pr r) + length (Cr r)) <= lsum R (fun r => length (Lr r) + 2))
  by (apply lsum_le; intros r _; apply map_euler, component_ok).
rewrite !lsum_plus, lsum_const in Le. rewrite EP, EC, EL in Le. exact Le.
Qed.

(** *** 成分と Area のグラフ H *)

Definition hdec : forall x y : Point + Area, {x = y} + {x <> y}.
Proof. decide equality; [apply Nat.eq_dec | apply eq_listcircuit_dec]. Defined.

Fixpoint area_in (K : list Area) (c : Circuit) : Area :=
  match K with
  | [] => []
  | a :: K' => if in_dec eq_listline_dec c a then a else area_in K' c
  end.

Definition area_of (c : Circuit) : Area := area_in A c.

Lemma area_in_spec (K : list Area) (c : Circuit) :
  (exists a, In a K /\ In c a) -> In (area_in K c) K /\ In c (area_in K c).
Proof.
induction K as [| a K IH]; intros [b [Hb Hc]]; simpl; [contradiction |].
destruct (in_dec eq_listline_dec c a) as [Y | N]; [split; [now left | exact Y] |].
destruct Hb as [<- | Hb]; [contradiction |].
destruct IH as [H1 H2]; [exists b; tauto | split; [now right | exact H2]].
Qed.

Lemma area_of_spec (a : Area) (c : Circuit) : In a A -> In c a -> area_of c = a.
Proof.
getCS; intros Ha Hc; destruct (area_in_spec A c ltac:(exists a; tauto)) as [H1 H2].
exact (AA c _ _ H1 Ha H2 Hc).
Qed.

Definition VH : list (Point + Area) := map inl R ++ map inr A.
Definition EH : list ((Point + Area) * (Point + Area)) :=
  map (fun c => (inl (rep (cpt c)), inr (area_of c))) (remove eq_listline_dec o C).

Definition vtx (x : object) : Point + Area :=
  match x with
  | o_point p => inl (rep p)
  | o_line l => inl (rep (fst l))
  | o_circuit c => inl (rep (cpt c))
  | o_area a => inr a
  end.

Lemma o_not_in_area (a : Area) : In a A -> ~ In o a.
Proof. getCS; intros Ha Ho; apply (O2 a Ha), (In_EqIn Rot rotSame o _ Ho). Qed.

Lemma connect_H (x y : object) : PLCAconnect P L C A x y -> gconn EH (vtx x) (vtx y).
Proof.
induction 1 as [p l Hp Hl Hpl | l c Hl Hc Hlc | c a Hc Ha Hca | x y _ IH | x y z _ IH1 _ IH2].
- simpl; destruct Hpl as [<- | <-]; [constructor |].
  rewrite (line_rep l (In_LIn _ _ Hl)); constructor.
- simpl; apply LIn_cases in Hlc; destruct Hlc as [I | I].
  + rewrite (proj1 (circ_rep c l Hc I)); constructor.
  + rewrite <- (line_rep l (In_LIn _ _ Hl)).
    assert (E := proj1 (circ_rep c (reverse l) Hc I)); destruct l; simpl in *; rewrite E; constructor.
- simpl; apply (g_step _ _ (inr a)); [left | constructor].
  unfold EH; rewrite <- (area_of_spec a c Ha Hca).
  apply (in_map (fun c => (inl (rep (cpt c)), inr (area_of c)))), in_in_remove; [| exact Hc].
  intros ->; exact (o_not_in_area a Ha Hca).
- apply gconn_sym, IH.
- exact (gconn_trans _ _ _ _ IH1 IH2).
Qed.

Definition edgef (c : Circuit) : (Point + Area) * (Point + Area) := (inl (rep (cpt c)), inr (area_of c)).

Lemma NoDup_VH : NoDup VH.
Proof.
apply NoDup_app_gen; [apply NoDup_map_inj; [intros x y E; injection E; auto | exact NoDup_R] |
  apply NoDup_map_inj; [intros x y E; injection E; auto | exact NoDup_A] |].
intros x H1 H2; apply in_map_iff in H1, H2; destruct H1 as [? [<- _]], H2 as [? [E _]]; discriminate.
Qed.

(** H の辺の一部 K だけで連結なら、k + |A| ≤ |K| + 1 *)
Lemma H_bound (K : list Circuit) :
  (forall c, In c K -> In c C /\ c <> o) -> gconnected VH (map edgef K) -> length R + length A <= S (length K).
Proof.
assert (CS' := CS); destruct CS' as (PL & LP & LC & CL & CA & AC & O1 & O2 & CC & AA & DP & DL & DC & DA).
intros HK Hc. assert (Le := connected_edges hdec (map edgef K) VH NoDup_VH).
unfold VH in Le; rewrite length_app, !length_map in Le. apply Le; [| exact Hc].
intros e He; apply in_map_iff in He; destruct He as [c [<- Hc']]; destruct (HK c Hc') as [HcC Nc].
unfold edgef; simpl; split; apply in_or_app; [left; apply in_map, In_R, cpt_in, HcC | right].
destruct (CA c HcC Nc) as [a [Ica Ha]]; rewrite (area_of_spec a c Ha Ica); apply in_map, Ha.
Qed.

Lemma H_conn : gconnected VH EH.
Proof.
intros v w Hv Hw.
assert (Obj : forall v, In v VH -> exists x, OIn P L C A x /\ vtx x = v).
{ clear v w Hv Hw; intros v Hv; unfold VH in Hv; apply in_app_or in Hv; destruct Hv as [Hv | Hv]; apply in_map_iff in Hv;
    destruct Hv as [r [<- Hr]].
  - destruct (In_R_inv r Hr) as [p [Hp ->]]; exists (o_point p); split; [exact Hp | reflexivity].
  - exists (o_area r); split; [exact Hr | reflexivity]. }
destruct (Obj v Hv) as [x [Hx <-]], (Obj w Hw) as [y [Hy <-]].
apply connect_H, CN; assumption.
Qed.

Theorem H_count : length R + length A <= length C.
Proof.
assert (CS' := CS); destruct CS' as (PL & LP & LC & CL & CA & AC & O1 & O2 & CC & AA & DP & DL & DC & DA).
assert (Le := connected_edges hdec EH VH).
unfold VH, EH in Le; rewrite length_app, !length_map in Le.
rewrite <- (remove_length_in eq_listline_dec o C NoDup_C O1).
apply Le.
- apply NoDup_app_gen; [apply NoDup_map_inj; [intros x y E; injection E; auto | exact NoDup_R] |
    apply NoDup_map_inj; [intros x y E; injection E; auto | exact NoDup_A] |].
  intros x H1 H2; apply in_map_iff in H1, H2; destruct H1 as [? [<- _]], H2 as [? [E _]]; discriminate.
- intros e He; apply in_map_iff in He; destruct He as [c [<- Hc]]; apply in_remove in Hc; destruct Hc as [Hc Nc].
  simpl; split; apply in_or_app; [left; apply in_map, In_R, cpt_in, Hc | right].
  destruct (CA c Hc Nc) as [a [Ica Ha]]; rewrite (area_of_spec a c Ha Ica); apply in_map, Ha.
- intros v w Hv Hw.
  assert (Obj : forall v, In v (map inl R ++ map inr A) -> exists x, OIn P L C A x /\ vtx x = v).
  { clear v w Hv Hw; intros v Hv; apply in_app_or in Hv; destruct Hv as [Hv | Hv]; apply in_map_iff in Hv;
      destruct Hv as [r [<- Hr]].
    - destruct (In_R_inv r Hr) as [p [Hp ->]]; exists (o_point p); split; [exact Hp | reflexivity].
    - exists (o_area r); split; [exact Hr | reflexivity]. }
  destruct (Obj v Hv) as [x [Hx <-]], (Obj w Hw) as [y [Hy <-]].
  apply connect_H, CN; assumption.
Qed.

(** *** 結論 *)

(** つねに |P| + 2|A| ≤ |L| + |C| *)
Theorem PLCA_euler_le : length P + 2 * length A <= length L + length C.
Proof. assert (H1 := sum_components); assert (H2 := H_count); lia. Qed.

(** euler が成り立つなら、H は木（辺の数 |C| − 1 = 頂点の数 k + |A| − 1）で、各成分は球面 *)
Theorem euler_tight : PLCAeuler P L C A ->
  length R + length A = length C /\
  forall r, In r R -> length (Pr r) + length (Cr r) = length (Lr r) + 2.
Proof.
unfold PLCAeuler; intro Eu.
assert (H1 := sum_components); assert (H2 := H_count).
split; [lia |].
assert (EP : lsum R (fun r => length (Pr r)) = length P)
  by (apply (lsum_filter rep); [exact NoDup_R | intros; apply In_R; assumption]).
assert (EL : lsum R (fun r => length (Lr r)) = length L).
{ apply (lsum_filter (fun l => rep (fst l))); [exact NoDup_R |].
  intros l Hl; apply In_R, (pt_in l (In_LIn _ _ Hl)). }
assert (EC : lsum R (fun r => length (Cr r)) = length C)
  by (apply (lsum_filter (fun c => rep (cpt c))); [exact NoDup_R | intros; apply In_R, cpt_in; assumption]).
apply lsum_le_eq; [intros r _; apply map_euler, component_ok |].
rewrite !lsum_plus, lsum_const, EP, EC, EL; unfold Point in *; lia.
Qed.

End Components.
