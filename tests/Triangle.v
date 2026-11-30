(** * 論文 図6 の三角形が平面であることの証明

    PLCAembedding の 9 条件が実際に満たせること（定義が矛盾していないこと）の確認。 *)

From Stdlib Require Import QArith Lqa ZArith List Bool.
From PLCA Require Import PLCAobject PLCAgeometry PLCAembedding.
Import ListNotations.

Definition tP : list Point := [0; 1; 2]%nat.
Definition tL : list Line := [(0,1); (2,1); (2,0)]%nat.
Definition tC : list Circuit := [[(0,1);(1,2);(2,0)]; [(2,1);(1,0);(0,2)]]%nat.
Definition ta : Area := [[(2,1);(1,0);(0,2)]%nat].
Definition tA : list Area := [ta].
Definition to : Circuit := [(0,1);(1,2);(2,0)]%nat.

(** p0 = (0,1), p1 = (1,0), p2 = (0,0) *)
Definition temb (p : Point) : QP :=
  match p with 0%nat => (0, 1) | 1%nat => (1, 0) | _ => (0, 0) end%Q.

(** Qle_bool の場合分け *)
Lemma Qle_bool_spec (x y : Q) :
  (Qle_bool x y = true /\ x <= y) \/ (Qle_bool x y = false /\ y < x).
Proof.
destruct (Qle_bool x y) eqn:E.
- left; split; [reflexivity | now apply Qle_bool_iff].
- right; split; [reflexivity |].
  apply Qnot_le_lt; intro H; apply Qle_bool_iff in H; congruence.
Qed.

Ltac qbool_cases :=
  repeat match goal with
  | |- context [Qle_bool ?x ?y] =>
      let E := fresh "E" in let H := fresh "H" in
      destruct (Qle_bool_spec x y) as [[E H] | [E H]]; rewrite E; cbn -[Qle_bool] in *
  end.

Ltac unfold_wind :=
  unfold area_wind, wind, sumZ, wind_edge, Qltb, src, dst, ta, to, temb, cross in *; cbn -[Qle_bool Qplus Qminus Qmult Qopp] in *.

Ltac in_list H := cbn in H; repeat (destruct H as [H | H]; [subst |]); try contradiction.

(** 三角形の内部の点 *)
Definition inside (q : QP) : Prop := 0 < fst q /\ 0 < snd q /\ fst q + snd q < 1.

Lemma inside_not_on_drawing : forall q, inside q -> ~ on_drawing tL temb q.
Proof.
intros [x y] [Hx [Hy Hs]] [l [Hl Hon]]; simpl in *.
in_list Hl; unfold on_line, on_seg, src, dst, temb, cross in Hon; simpl in Hon;
  destruct Hon as [Hc _]; lra.
Qed.

(** 境界上の点は図形の上にある *)
Lemma bottom_on_drawing : forall x y, y == 0 -> 0 <= x <= 1 -> on_drawing tL temb (x, y).
Proof.
intros x y Hy0 Hx; exists (2,1)%nat; split; [simpl; auto |].
unfold on_line, on_seg, src, dst, temb, cross; simpl; rewrite ?Hx0, ?Hy0; repeat split; try nra; ring_simplify; lra.
Qed.

Lemma left_on_drawing : forall x y, x == 0 -> 0 <= y <= 1 -> on_drawing tL temb (x, y).
Proof.
intros x y Hx0 Hy; exists (2,0)%nat; split; [simpl; auto |].
unfold on_line, on_seg, src, dst, temb, cross; simpl; rewrite ?Hx0, ?Hy0; repeat split; try nra; ring_simplify; lra.
Qed.

(** 巻き数の計算：図形の外では 0 か 1、1 なら内部 *)
Lemma tri_area_wind : forall q,
  (area_wind temb ta q = 0%Z \/ area_wind temb ta q = 1%Z) /\
  (area_wind temb ta q = 1%Z -> 0 <= fst q /\ 0 <= snd q /\ fst q + snd q < 1).
Proof.
intros [x y]; unfold_wind; qbool_cases; simpl; split; auto; intros; try discriminate; lra.
Qed.

Lemma tri_in_area : forall q, in_area tL temb ta q -> inside q.
Proof.
intros [x y] [Hoff Hw].
destruct (proj2 (tri_area_wind (x, y)) Hw) as [Hx [Hy Hs]]; simpl in *.
unfold inside; simpl; repeat split; try lra.
- destruct (Qlt_le_dec 0 x); [assumption |].
  exfalso; apply Hoff. apply left_on_drawing; lra.
- destruct (Qlt_le_dec 0 y); [assumption |].
  exfalso; apply Hoff. apply bottom_on_drawing; lra.
Qed.

(** outermost の巻き数（頂点・辺はすべて outermost 上なので使わないが、計算の確認） *)
Example tri_outer_inside : wind temb to (1#4, 1#4)%Q = (-1)%Z := eq_refl.

Theorem triangle_embedding : PLCAembedding tP tL tA to temb.
Proof.
constructor.
- (* 単射 *)
  intros p1 p2 H1 H2 [Hx Hy]; in_list H1; in_list H2; reflexivity || (simpl in *; lra).
- (* Point は端点以外で Line に乗らない *)
  intros p l Hp Hl Hon; in_list Hp; in_list Hl;
    unfold InPL; simpl; auto;
    unfold on_line, on_seg, src, dst, temb, cross in Hon; simpl in Hon; destruct Hon as [Hc _]; lra.
- (* Line 同士は共通端点以外で交わらない *)
  intros l1 l2 [x y] H1 H2 Hne Ho1 Ho2; in_list H1; in_list H2;
    try solve [exfalso; apply Hne; apply ul_refl];
    unfold on_line, on_seg, src, dst, temb, cross in Ho1, Ho2; simpl in Ho1, Ho2;
    destruct Ho1 as [C1 [X1 Y1]]; destruct Ho2 as [C2 [X2 Y2]];
    ring_simplify in C1; ring_simplify in C2;
    first [ exists 0%nat; unfold InPL, QPeq; simpl; repeat split; auto; lra
          | exists 1%nat; unfold InPL, QPeq; simpl; repeat split; auto; lra
          | exists 2%nat; unfold InPL, QPeq; simpl; repeat split; auto; lra ].
- (* Area の巻き数は 0 か 1 *)
  intros a q Ha _; in_list Ha; apply tri_area_wind.
- (* 境界以外の Point はない：すべての Point が Area の周に乗っている *)
  intros a p Ha Hp Hn; in_list Ha; in_list Hp; exfalso; apply Hn;
    exists [(2,1);(1,0);(0,2)]%nat; simpl.
  + exists (1,0)%nat; unfold InPL; simpl; auto 6.
  + exists (2,1)%nat; unfold InPL; simpl; auto 6.
  + exists (2,1)%nat; unfold InPL; simpl; auto 6.
- (* 境界以外の Line はない *)
  intros a l Ha Hl Hn; in_list Ha; in_list Hl; exfalso; apply Hn;
    exists [(2,1);(1,0);(0,2)]%nat; simpl; auto 8.
- (* Area の領域は連結：内部は凸なので 2 点を結ぶ線分で足りる *)
  intros a q1 q2 Ha H1 H2; in_list Ha.
  apply tri_in_area in H1, H2.
  exists []; simpl; split; [| exact I].
  intros z Hz; apply inside_not_on_drawing.
  destruct (on_seg_param _ _ _ Hz) as [t [[T0 T1] [Ex Ey]]].
  destruct q1 as [x1 y1], q2 as [x2 y2], z as [zx zy];
    unfold inside in *; simpl in *.
  destruct H1 as [A1 [B1 C1]], H2 as [A2 [B2 C2]].
  rewrite Ex, Ey; repeat split.
  + now apply convex_pos.
  + now apply convex_pos.
  + assert (Hp := convex_pos (1 - x1 - y1) (1 - x2 - y2) t ltac:(lra) ltac:(lra) ltac:(lra)).
    ring_simplify in Hp. ring_simplify. lra.
- (* outermost の外に Point はない：すべて outermost 上 *)
  intros p Hp Hn; in_list Hp; exfalso; apply Hn; unfold point_on_circuit, to; simpl.
  + exists (0,1)%nat; unfold InPL; simpl; auto.
  + exists (0,1)%nat; unfold InPL; simpl; auto.
  + exists (1,2)%nat; unfold InPL; simpl; auto.
- (* outermost の外に Line はない *)
  intros l Hl Hn; in_list Hl; exfalso; apply Hn; unfold line_on_circuit, to, reverse; simpl; auto 6.
Qed.

Theorem triangle_planar : PLCAplanar tP tL tC tA to.
Proof. exists temb; exact triangle_embedding. Qed.

Print Assumptions triangle_planar.
