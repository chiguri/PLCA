(** * 有理数平面 Q×Q 上の初等幾何

    PLCA の埋め込みの定義に使う道具：
    - 線分上にあるかどうか [on_seg]
    - 有向閉折れ線のまわりの巻き数 [wind_edge]（1 辺ぶんの寄与）

    座標は Q なので、2 本の線分の交点や中点は必ず Q×Q に入る。
    そのため「Q×Q 上に共有点がない」ことは「実平面上で共有点がない」ことと一致する。 *)

From Stdlib Require Import QArith ZArith List Bool.
Import ListNotations.

Definition QP : Type := (Q * Q)%type.

Definition QPeq (a b : QP) : Prop := fst a == fst b /\ snd a == snd b.

(** 外積 (a - o) × (b - o)。正なら o→a→b が反時計回り（b は有向直線 o→a の左側）。 *)
Definition cross (o a b : QP) : Q :=
  (fst a - fst o) * (snd b - snd o) - (snd a - snd o) * (fst b - fst o).

(** q が閉線分 [a, b] 上にある：a, b, q が同一直線上で、q が a と b の間にある。 *)
Definition on_seg (q a b : QP) : Prop :=
  cross a b q == 0 /\
  (fst a - fst q) * (fst b - fst q) <= 0 /\
  (snd a - snd q) * (snd b - snd q) <= 0.

Definition midpoint (a b : QP) : QP :=
  ((fst a + fst b) / 2, (snd a + snd b) / 2).

Definition Qltb (x y : Q) : bool := negb (Qle_bool y x).

(** 有向辺 a→b の、点 q まわりの巻き数への寄与。
    q から +x 方向へ伸ばした半直線と辺の交差を符号つきで数える（半開区間の規則で頂点の二重計上を避ける）。
    q が辺上にないとき、閉折れ線全体で和をとると巻き数になる。 *)
Definition wind_edge (q a b : QP) : Z :=
  if Qle_bool (snd a) (snd q) && Qltb (snd q) (snd b) then
    (if Qltb 0 (cross a b q) then 1%Z else 0%Z)
  else if Qle_bool (snd b) (snd q) && Qltb (snd q) (snd a) then
    (if Qltb (cross a b q) 0 then (-1)%Z else 0%Z)
  else 0%Z.

(** ** 線分の基本補題 *)

From Stdlib Require Import Lqa.

(** 1 次元：w が u と v の間にあれば、w = u + t (v - u) となる t ∈ [0,1] がある *)
Lemma between_param :
  forall u v w : Q, ~ u == v -> (u - w) * (v - w) <= 0 ->
  exists t, 0 <= t <= 1 /\ w == u + t * (v - u).
Proof.
intros u v w Hne Hb.
assert (Hd : ~ v - u == 0) by (intro H; apply Hne; lra).
exists ((w - u) / (v - u)); split.
- destruct (Qlt_le_dec u v) as [Hlt | Hle].
  + assert (Hpos : 0 < v - u) by lra.
    assert (u <= w <= v) by nra.
    split.
    * apply Qle_shift_div_l; lra.
    * apply Qle_shift_div_r; lra.
  + assert (Hlt : v < u) by (destruct (Qeq_dec u v); [contradiction | apply Qle_lteq in Hle; destruct Hle as [|E]; [assumption | symmetry in E; contradiction]]).
    assert (v <= w <= u) by nra.
    assert (Heq : (w - u) / (v - u) == (u - w) / (u - v)) by (field; split; lra).
    rewrite Heq.
    assert (Hpos : 0 < u - v) by lra.
    split.
    * apply Qle_shift_div_l; lra.
    * apply Qle_shift_div_r; lra.
- field; exact Hd.
Qed.

Lemma Qsq_nonneg : forall x : Q, 0 <= x * x.
Proof.
intro x; destruct (Qlt_le_dec x 0).
- setoid_replace (x * x) with ((- x) * (- x)) by ring. apply Qmult_le_0_compat; lra.
- apply Qmult_le_0_compat; lra.
Qed.

Lemma Qsq_le_0 : forall x : Q, x * x <= 0 -> x == 0.
Proof. intros; nra. Qed.

(** 線分上の点の媒介変数表示 *)
Lemma on_seg_param :
  forall z a b, on_seg z a b ->
  exists t, 0 <= t <= 1 /\
    fst z == fst a + t * (fst b - fst a) /\ snd z == snd a + t * (snd b - snd a).
Proof.
intros [zx zy] [ax ay] [bx by_] [Hc [Hx Hy]]; unfold cross in Hc; simpl in *.
destruct (Qeq_dec ax bx) as [Ex | Nx].
- (* 縦の線分（または 1 点） *)
  assert (Zx : zx == ax) by (rewrite <- Ex in Hx; assert (Hq := Qsq_le_0 (ax - zx) Hx); lra).
  destruct (Qeq_dec ay by_) as [Ey | Ny].
  + assert (Zy : zy == ay) by (rewrite <- Ey in Hy; assert (Hq := Qsq_le_0 (ay - zy) Hy); lra).
    exists 0; repeat split; try lra.
  + destruct (between_param ay by_ zy Ny Hy) as [t [Ht Hzy]].
    exists t; repeat split; try lra.
    rewrite Zx, Ex; ring.
- destruct (between_param ax bx zx Nx Hx) as [t [Ht Hzx]].
  exists t; repeat split; try lra.
  (* 共線性から y 座標も同じ t で書ける *)
  assert (Hd : ~ bx - ax == 0) by (intro; apply Nx; lra).
  assert (H0 : (bx - ax) * (zy - (ay + t * (by_ - ay))) == 0).
  { rewrite Hzx in Hc. ring_simplify. ring_simplify in Hc. lra. }
  apply Qmult_integral in H0; destruct H0 as [H0 | H0]; [contradiction | lra].
Qed.

Lemma param_on_seg :
  forall z a b t, 0 <= t <= 1 ->
    fst z == fst a + t * (fst b - fst a) -> snd z == snd a + t * (snd b - snd a) ->
    on_seg z a b.
Proof.
intros [zx zy] [ax ay] [bx by_] t [Ht0 Ht1] Hx Hy; unfold on_seg, cross; simpl in *.
assert (Htt : 0 <= t * (1 - t)) by (apply Qmult_le_0_compat; lra).
rewrite Hx, Hy; repeat split.
- ring.
- assert (E : (ax - (ax + t * (bx - ax))) * (bx - (ax + t * (bx - ax))) == - (t * (1 - t)) * ((bx - ax) * (bx - ax))) by ring.
  rewrite E. assert (Hs : 0 <= (bx - ax) * (bx - ax)) by apply Qsq_nonneg.
  assert (Hp := Qmult_le_0_compat _ _ Htt Hs). lra.
- assert (E : (ay - (ay + t * (by_ - ay))) * (by_ - (ay + t * (by_ - ay))) == - (t * (1 - t)) * ((by_ - ay) * (by_ - ay))) by ring.
  rewrite E. assert (Hs : 0 <= (by_ - ay) * (by_ - ay)) by apply Qsq_nonneg.
  assert (Hp := Qmult_le_0_compat _ _ Htt Hs). lra.
Qed.

(** 正の 2 数の内分点は正 *)
Lemma convex_pos : forall a b t : Q, 0 < a -> 0 < b -> 0 <= t <= 1 -> 0 < a + t * (b - a).
Proof.
intros a b t Ha Hb [T0 T1].
destruct (Qlt_le_dec a b) as [Hab | Hba].
- assert (0 <= t * (b - a)) by (apply Qmult_le_0_compat; lra). lra.
- assert (0 <= (1 - t) * (a - b)) by (apply Qmult_le_0_compat; lra).
  setoid_replace (a + t * (b - a)) with (b + (1 - t) * (a - b)) by ring. lra.
Qed.
