(** * 頂点条件の必要性を示す例：頂点条件以外は満たすのに平面に描けない PLCA 式

    2 つの正方形 Q1 = u-a-v-b, Q2 = u-c-v-d が、向かい合う 2 点 u, v だけを共有する。
    Circuit は各正方形を一周するもの（両向き）だけにする。
      u = 0, a = 1, v = 2, b = 3, c = 4, d = 5
      C = [Q1; Q1r; Q2; Q2r],  o = Q1r,  A = [[Q1]; [Q2]; [Q2r]]
    |P| = 6, |L| = 8, |C| = 4, |A| = 3 なので 6 - 8 - 4 + 2*3 = 0。

    実際に平面に描くと、u と v を 4 本の長さ 2 の道で結んだ図になり、
    面の境界は Q1 と Q2 の辺が混ざった 4 角形になる。Q1・Q2 そのものは面の境界にならない。

    - two_squares_old_conditions：constraints・consistency・connected・euler は満たす
    - two_squares_not_planar：埋め込みはない
    - two_squares_not_vertex：頂点条件（PLCAvertex.v）は満たさない
    この例をきっかけに、2026-12-01 に頂点条件を平面性条件へ追加した。 *)

From Stdlib Require Import List Arith Permutation Lia.
From PLCA Require Import EqIn Rotate SetRemove PLCAobject PLCAtrail PLCApath
  PLCAconstraints PLCAconsistency PLCAplanar PLCAequiv.
Import ListNotations.

Definition xP : list Point := [0; 1; 2; 3; 4; 5].
Definition xL : list Line := [(0,1); (1,2); (2,3); (3,0); (0,4); (4,2); (2,5); (5,0)].
Definition Q1  : Circuit := [(0,1); (1,2); (2,3); (3,0)].
Definition Q1r : Circuit := [(0,3); (3,2); (2,1); (1,0)].
Definition Q2  : Circuit := [(0,4); (4,2); (2,5); (5,0)].
Definition Q2r : Circuit := [(0,5); (5,2); (2,4); (4,0)].
Definition xC : list Circuit := [Q1; Q1r; Q2; Q2r].
Definition xA : list Area := [[Q1]; [Q2]; [Q2r]].
Definition xo : Circuit := Q1r.

Lemma Q1r_is_reverse : Q1r = reverse_linelist Q1.
Proof. reflexivity. Qed.
Lemma Q2r_is_reverse : Q2r = reverse_linelist Q2.
Proof. reflexivity. Qed.

(** ** 補助タクティク *)

(** 具体的なリストへの所属を場合分けする *)
Ltac in_cases H :=
  cbn [In] in H;
  repeat (destruct H as [H | H]; [match type of H with (_, _) = (_, _) => injection H as <- <- | _ => subst end |]);
  try contradiction.

(** eq_ul の否定 *)
Ltac not_eq_ul H :=
  inversion H; subst; unfold reverse in *; cbn in *; try discriminate; congruence.

(** LIn x l の否定 *)
Ltac not_lin :=
  let H := fresh in intro H; unfold LIn in H; cbn [EqIn] in H;
  repeat (destruct H as [H | H]; [not_eq_ul H |]); try contradiction.

(** set_remove を具体的に計算する *)
Ltac compute_set_remove :=
  unfold xP, xL, xC, xA, xo, Q1, Q1r, Q2, Q2r;
  repeat (cbn [set_remove];
          match goal with
          | |- context [if ?D then _ else _] =>
              destruct D as [?E | ?N]; [try (exfalso; congruence) | try (exfalso; congruence)]
          end).

(** Rot の否定：Rot なら並べ替えなので、片方にしかない Line があれば矛盾 *)
Lemma not_Rot_by_elem (c c' : Circuit) (l : Line) : In l c' -> ~ In l c -> ~ Rot c c'.
Proof.
intros H1 H2 R. apply H2. exact (Permutation_in l (Permutation_sym (Rot_Permutation c c' R)) H1).
Qed.

Ltac not_rot :=
  let R := fresh in intro R;
  first [ refine (not_Rot_by_elem _ _ (0,1) _ _ R); [cbn; tauto | cbn; intuition discriminate]
        | refine (not_Rot_by_elem _ _ (0,3) _ _ R); [cbn; tauto | cbn; intuition discriminate]
        | refine (not_Rot_by_elem _ _ (0,4) _ _ R); [cbn; tauto | cbn; intuition discriminate]
        | refine (not_Rot_by_elem _ _ (0,5) _ _ R); [cbn; tauto | cbn; intuition discriminate] ].

(** eq_area の不変量：a' の各 Circuit は a のどれかの回転 *)
Lemma eq_area_rot (a a' : Area) : eq_area a a' -> forall x, In x a' -> exists y, In y a /\ Rot y x.
Proof.
induction 1 as [a1 a2 P | a c1 c2 R | a1 a2 a3 H1 IH1 H2 IH2]; intros x Hx.
- exists x; split; [exact (Permutation_in x (Permutation_sym P) Hx) | apply rotSame].
- destruct Hx as [<- | Hx]; [exists c1; split; [left; reflexivity | exact R] | exists x; split; [right; exact Hx | apply rotSame]].
- destruct (IH2 x Hx) as [y [Hy Ry]]; destruct (IH1 y Hy) as [z [Hz Rz]].
  exists z; split; [exact Hz | exact (Rot_trans _ _ _ Rz Ry)].
Qed.

(** ** 平面性条件 *)

Lemma x_constraints : PLCAconstraints xL xC xA xo.
Proof.
unfold PLCAconstraints; split; [| split; [| split]].
- intros l Hl; in_cases Hl; unfold Line_constraint; cbn; discriminate.
- intros c Hc; in_cases Hc; unfold Circuit_constraints; (split; [| cbn; lia]);
    eexists; eexists;
    repeat (apply step_trail; [| discriminate | not_lin]); apply nil_trail.
- intros a Ha; in_cases Ha; unfold Area_constraints; (split; [| split; [| cbn; lia]]).
  all: try (intros c1 c2 H1 H2 Hne; in_cases H1; in_cases H2; congruence).
  all: intros c Hc; in_cases Hc; compute_set_remove; cbn; tauto.
- unfold oconstraint, xo, Q1r.
  exists 0, 3, [3; 2; 1; 0], [(3,2); (2,1); (1,0)]; split; [reflexivity | split; [| cbn; lia]].
  repeat (apply step_path; [| cbn; intuition discriminate]); apply nil_path.
Qed.

Lemma x_consistency : PLCAconsistency xP xL xC xA xo.
Proof.
unfold PLCAconsistency; repeat split.
- (* PL *) intros p Hp; in_cases Hp.
  + exists (0,1); split; [cbn; tauto | unfold InPL; cbn; auto].
  + exists (0,1); split; [cbn; tauto | unfold InPL; cbn; auto].
  + exists (1,2); split; [cbn; tauto | unfold InPL; cbn; auto].
  + exists (2,3); split; [cbn; tauto | unfold InPL; cbn; auto].
  + exists (0,4); split; [cbn; tauto | unfold InPL; cbn; auto].
  + exists (2,5); split; [cbn; tauto | unfold InPL; cbn; auto].
- (* LP *) intros p l Hl Hp; in_cases Hl; unfold InPL in Hp; cbn in Hp;
    destruct Hp as [<- | <-]; cbn; tauto.
- (* LC *) intros l Hl; unfold LIn in Hl; cbn [EqIn] in Hl;
    repeat (destruct Hl as [Hl | Hl]; [apply eq_ul_sym, eq_ul_cases in Hl; destruct Hl as [-> | ->]; unfold reverse; cbn |]);
    try contradiction;
    first [ exists Q1; split; cbn; tauto | exists Q1r; split; cbn; tauto
          | exists Q2; split; cbn; tauto | exists Q2r; split; cbn; tauto ].
- (* CL *) intros l c Hc Hl; in_cases Hc; in_cases Hl; unfold LIn; cbn [EqIn];
    repeat first [ left; apply ul_refl | left; apply reverse_ul; reflexivity | right ].
- (* CA *) intros c Hc Hne; in_cases Hc; try (exfalso; apply Hne; reflexivity).
  + exists [Q1]; split; cbn; tauto.
  + exists [Q2]; split; cbn; tauto.
  + exists [Q2r]; split; cbn; tauto.
- (* AC *) intros c a Ha Hc; in_cases Ha; in_cases Hc; cbn; tauto.
- (* O1 *) cbn; tauto.
- (* O2 *) intros a Ha; in_cases Ha; unfold RIn; cbn [EqIn]; intros [R | []]; revert R; not_rot.
- (* Circuitconsistency *)
  intros l c1 c2 H1 H2 L1 L2; in_cases H1; in_cases H2; try reflexivity;
    in_cases L1; cbn in L2; intuition discriminate.
- (* Areaconsistency *)
  intros c a1 a2 H1 H2 C1 C2; in_cases H1; in_cases H2; try reflexivity;
    in_cases C1; in_cases C2; discriminate.
- (* DistinctP *) intros p Hp; in_cases Hp; compute_set_remove; cbn; intuition discriminate.
- (* DistinctL *) intros l Hl; in_cases Hl; compute_set_remove; not_lin.
- (* DistinctC *) intros c Hc; in_cases Hc; compute_set_remove; unfold RIn; cbn [EqIn];
    intros H; repeat (destruct H as [H | H]; [revert H; not_rot |]); contradiction.
- (* DistinctA *) intros a Ha; in_cases Ha; compute_set_remove; unfold AIn; cbn [EqIn];
    intros H; repeat (destruct H as [H | H];
      [ destruct (eq_area_rot _ _ H _ (or_introl eq_refl)) as [y [Hy R]]; in_cases Hy; revert R; not_rot |]);
    contradiction.
Qed.

(** すべての対象は点 u (= 0) につながる *)
Lemma x_connect_hub : forall x, OIn xP xL xC xA x -> PLCAconnect xP xL xC xA x (o_point 0).
Proof.
assert (Hl01 : PLCAconnect xP xL xC xA (o_line (0,1)) (o_point 0))
  by (apply SYMME, PLcon; cbn; auto; unfold InPL; auto).
assert (Hpt : forall p q, In (p,q) xL -> PLCAconnect xP xL xC xA (o_line (p,q)) (o_point p))
  by (intros p q H; apply SYMME, PLcon; [ | exact H | unfold InPL; cbn; auto ];
      in_cases H; cbn; tauto).
assert (Hpt2 : forall p q, In (p,q) xL -> PLCAconnect xP xL xC xA (o_line (p,q)) (o_point q))
  by (intros p q H; apply SYMME, PLcon; [ | exact H | unfold InPL; cbn; auto ];
      in_cases H; cbn; tauto).
assert (P1 : PLCAconnect xP xL xC xA (o_point 1) (o_point 0))
  by (eapply TRANS; [apply SYMME, (Hpt2 0 1); cbn; tauto | exact Hl01]).
assert (P2 : PLCAconnect xP xL xC xA (o_point 2) (o_point 0))
  by (eapply TRANS; [apply SYMME, (Hpt2 1 2); cbn; tauto | eapply TRANS; [apply (Hpt 1 2); cbn; tauto | exact P1]]).
assert (P3 : PLCAconnect xP xL xC xA (o_point 3) (o_point 0))
  by (eapply TRANS; [apply SYMME, (Hpt 3 0); cbn; tauto | apply (Hpt2 3 0); cbn; tauto]).
assert (P4 : PLCAconnect xP xL xC xA (o_point 4) (o_point 0))
  by (eapply TRANS; [apply SYMME, (Hpt2 0 4); cbn; tauto | apply (Hpt 0 4); cbn; tauto]).
assert (P5 : PLCAconnect xP xL xC xA (o_point 5) (o_point 0))
  by (eapply TRANS; [apply SYMME, (Hpt 5 0); cbn; tauto | apply (Hpt2 5 0); cbn; tauto]).
assert (Pt : forall p, In p xP -> PLCAconnect xP xL xC xA (o_point p) (o_point 0)).
{ intros p Hp; in_cases Hp; auto. apply (PLCAconnectReflectivity xP xL xC xA xo); [exact x_constraints | exact x_consistency | cbn; tauto]. }
assert (Ln : forall l, In l xL -> PLCAconnect xP xL xC xA (o_line l) (o_point 0)).
{ intros [p q] H; eapply TRANS; [apply (Hpt p q H) | apply Pt]. in_cases H; cbn; tauto. }
assert (Ci : forall c, In c xC -> PLCAconnect xP xL xC xA (o_circuit c) (o_point 0)).
{ intros c Hc.
  assert (H : exists l, In l xL /\ LIn l c).
  { in_cases Hc; [exists (0,1) | exists (0,1) | exists (0,4) | exists (0,4)];
      (split; [cbn; tauto | unfold LIn; cbn [EqIn];
        repeat first [ left; apply ul_refl | left; apply reverse_ul; reflexivity | right ]]). }
  destruct H as [l [Hl Hlc]].
  eapply TRANS; [apply SYMME, LCcon; eauto | apply Ln, Hl]. }
intros x Hx; destruct x as [p | l | c | a]; cbn in Hx; auto.
assert (Ha : exists c, In c a /\ In c xC).
{ in_cases Hx; [exists Q1 | exists Q2 | exists Q2r]; split; cbn; tauto. }
destruct Ha as [c [Hca HcC]].
eapply TRANS; [apply SYMME, (CAcon xP xL xC xA c a); [exact HcC | exact Hx | exact Hca] | apply Ci, HcC].
Qed.

Lemma x_connected : PLCAconnected xP xL xC xA.
Proof.
intros o1 o2 H1 H2.
eapply TRANS; [apply x_connect_hub, H1 | apply SYMME, x_connect_hub, H2].
Qed.

Lemma x_euler : PLCAeuler xP xL xC xA.
Proof. reflexivity. Qed.

(** 頂点条件以外の条件（2026-11-30 時点の平面性条件）はすべて満たす *)
Theorem two_squares_old_conditions :
  PLCAconstraints xL xC xA xo /\ PLCAconsistency xP xL xC xA xo /\
  PLCAconnected xP xL xC xA /\ PLCAeuler xP xL xC xA.
Proof. split; [exact x_constraints | split; [exact x_consistency | split; [exact x_connected | exact x_euler]]]. Qed.

Print Assumptions two_squares_old_conditions.

(** ** 平面に描けないこと *)

From Stdlib Require Import QArith ZArith Lqa.
From PLCA Require Import PLCAgeometry PLCAembedding.

(** 辺を逆向きにたどると、巻き数への寄与は符号が反転する *)
Lemma wind_edge_rev (q a b : QP) : wind_edge q b a = (- wind_edge q a b)%Z.
Proof.
unfold wind_edge, Qltb, cross.
destruct (Qle_bool (snd a) (snd q)) eqn:E1, (Qle_bool (snd b) (snd q)) eqn:E2; cbn;
  try reflexivity.
all: match goal with
     | |- context [Qle_bool ?x 0] => destruct (Qle_bool x 0) eqn:F1
     | |- _ => idtac end;
     match goal with
     | |- context [Qle_bool 0 ?x] => destruct (Qle_bool 0 x) eqn:F2
     | |- _ => idtac end; cbn; try reflexivity.
all: exfalso;
  repeat match goal with
  | H : Qle_bool _ _ = true |- _ => apply Qle_bool_iff in H
  | H : Qle_bool ?x ?y = false |- _ =>
      let H' := fresh in assert (H' : ~ x <= y) by (intro H''; apply Qle_bool_iff in H''; congruence); clear H;
      apply Qnot_le_lt in H'
  end; nra.
Qed.

Lemma wind_reverse (emb : Point -> QP) (c : Circuit) (q : QP) :
  wind emb (reverse_linelist c) q = (- wind emb c q)%Z.
Proof.
unfold wind, reverse_linelist.
assert (Hrev : forall (f : Line -> Z) (l : list Line), sumZ f (rev l) = sumZ f l).
{ intros f l; apply sumZ_perm, Permutation_sym, Permutation_rev. }
rewrite Hrev, sumZ_map.
induction c as [| l c IH]; unfold sumZ in *; cbn in *; [reflexivity |].
rewrite IH. destruct l as [x y]; unfold src, dst, reverse; cbn.
rewrite wind_edge_rev; lia.
Qed.

Theorem two_squares_not_planar : ~ PLCAplanar xP xL xC xA xo.
Proof.
intros [emb E].
(* 点 c (= 4) は outermost Q1r の上にない *)
assert (Hnot_o : ~ point_on_circuit 4%nat xo).
{ intros [l [Hl Hp]]; unfold xo, Q1r in Hl; in_cases Hl; unfold InPL in Hp; cbn in Hp; lia. }
assert (Hnot_a : ~ point_on_area 4%nat [Q1]).
{ intros [c [l [Hc [Hl Hp]]]]; in_cases Hc; unfold Q1 in Hl; in_cases Hl; unfold InPL in Hp; cbn in Hp; lia. }
assert (Wo := emb_outer_point _ _ _ _ _ E 4%nat ltac:(cbn; tauto) Hnot_o).
assert (Wa := emb_area_point _ _ _ _ _ E [Q1] 4%nat ltac:(cbn; tauto) ltac:(cbn; tauto) Hnot_a).
change (area_wind emb [Q1] (emb 4%nat)) with (wind emb Q1 (emb 4%nat) + 0)%Z in Wa.
unfold xo in Wo; rewrite Q1r_is_reverse, wind_reverse in Wo.
lia.
Qed.

(** したがって、頂点条件なしの平面性条件だけでは平面にならない *)
Theorem old_conditions_not_sufficient :
  exists P L C A o,
    PLCAconstraints L C A o /\ PLCAconsistency P L C A o /\
    PLCAconnected P L C A /\ PLCAeuler P L C A /\ ~ PLCAplanar P L C A o.
Proof.
exists xP, xL, xC, xA, xo.
destruct two_squares_old_conditions as [H1 [H2 [H3 H4]]].
split; [exact H1 | split; [exact H2 | split; [exact H3 | split; [exact H4 | exact two_squares_not_planar]]]].
Qed.

(** ** 頂点条件を満たさないこと

    u (= 0) から出る Line は (0,1), (0,3), (0,4), (0,5) の 4 本だが、
    next_around でたどると (0,1) → (0,3) → (0,1) と戻り、(0,4) には届かない。 *)

From PLCA Require Import PLCAvertex.
From Stdlib Require Import Relations Bool.
Local Open Scope nat_scope.

Definition line_eqb (a b : Line) : bool := Nat.eqb (fst a) (fst b) && Nat.eqb (snd a) (snd b).

Lemma line_eqb_eq (a b : Line) : line_eqb a b = true <-> a = b.
Proof.
destruct a as [a1 a2], b as [b1 b2]; unfold line_eqb; simpl.
rewrite andb_true_iff, !Nat.eqb_eq; split; [intros [-> ->]; reflexivity | intro E; injection E; auto].
Qed.

(** 列の中で x の直後に来る Line をすべて集める（巡回を含む） *)
Fixpoint adj_nexts (l : list Line) (x : Line) : list Line :=
  match l with
  | a :: ((b :: _) as r) => (if line_eqb a x then [b] else []) ++ adj_nexts r x
  | _ => []
  end.

Definition nexts (c : list Line) (x : Line) : list Line :=
  adj_nexts c x ++ match c with [] => [] | h :: _ => if line_eqb (last c h) x then [h] else [] end.

Lemma adj_nexts_sound (l1 l2 : list Line) (x y : Line) : In y (adj_nexts (l1 ++ x :: y :: l2) x).
Proof.
induction l1 as [| a l1 IH].
- simpl. assert (E : line_eqb x x = true) by (apply line_eqb_eq; reflexivity). rewrite E; left; reflexivity.
- destruct l1 as [| b l1]; simpl in *; apply in_or_app; right; exact IH.
Qed.

Lemma nexts_sound (c : list Line) (x y : Line) : cyc_next c x y -> In y (nexts c x).
Proof.
intros [[l1 [l2 ->]] | [l ->]]; unfold nexts; apply in_or_app.
- left; apply adj_nexts_sound.
- right. change (last (y :: l ++ [x]) y) with (last ((y :: l) ++ [x]) y).
  rewrite last_last. assert (E : line_eqb x x = true) by (apply line_eqb_eq; reflexivity).
  rewrite E; left; reflexivity.
Qed.

Lemma next_around_S (d d' : Line) :
  next_around xC d d' -> d = (0,1) \/ d = (0,3) -> d' = (0,1) \/ d' = (0,3).
Proof.
intros [c [Hc Hn]] Hd; apply nexts_sound in Hn.
destruct Hd as [-> | ->]; in_cases Hc; vm_compute in Hn; intuition congruence.
Qed.

Theorem two_squares_not_vertex : ~ PLCAvertex xP xL xC.
Proof.
intro H.
assert (R : clos_refl_trans Line (next_around xC) (0,1) (0,4)).
{ apply (H 0); [cbn; tauto | split; [reflexivity | ] | split; [reflexivity | ]];
    unfold LIn; cbn [EqIn]; repeat first [ left; apply ul_refl | right ]. }
assert (Inv : forall d d', clos_refl_trans Line (next_around xC) d d' ->
                d = (0,1) \/ d = (0,3) -> d' = (0,1) \/ d' = (0,3)).
{ induction 1 as [d d' Hs | d | d1 d2 d3 _ IH1 _ IH2]; intro Hd; auto. now apply (next_around_S d). }
destruct (Inv _ _ R (or_introl eq_refl)) as [E | E]; discriminate.
Qed.

Print Assumptions old_conditions_not_sufficient.
Print Assumptions two_squares_not_vertex.
