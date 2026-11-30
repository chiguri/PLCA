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
