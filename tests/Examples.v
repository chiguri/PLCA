(** 定義の健全性チェック：具体的な埋め込みで巻き数を計算する。 *)
From Stdlib Require Import QArith ZArith List.
From PLCA Require Import PLCAobject PLCAgeometry PLCAembedding.
Import ListNotations.
Open Scope Z_scope.

(** 論文 図6 の三角形。p0 = 0, p1 = 1, p2 = 2。 *)
Definition tri_o : Circuit := [(0,1);(1,2);(2,0)]%nat.
Definition tri_a : Area := [[(2,1);(1,0);(0,2)]%nat].
(** p2 = (0,0), p1 = (1,0), p0 = (0,1)：Area の Circuit p2→p1→p0 は反時計回り *)
Definition tri_emb (p : Point) : QP :=
  match p with 0%nat => (0, 1) | 1%nat => (1, 0) | _ => (0, 0) end%Q.

Example tri_inside_area : area_wind tri_emb tri_a (1#3, 1#3)%Q = 1 := eq_refl.
Example tri_inside_outer : wind tri_emb tri_o (1#3, 1#3)%Q = -1 := eq_refl.
Example tri_outside_area : area_wind tri_emb tri_a (2, 2)%Q = 0 := eq_refl.
Example tri_outside_outer : wind tri_emb tri_o (2, 2)%Q = 0 := eq_refl.
(** 半直線がちょうど頂点を通る点でも正しく数える *)
Example tri_ray_vertex : area_wind tri_emb tri_a (-1, 1)%Q = 0 := eq_refl.
Example tri_ray_vertex2 : area_wind tri_emb tri_a (-1, 0)%Q = 0 := eq_refl.

(** 穴あき：外周の正方形 0-1-2-3 と、その中の三角形 4-5-6。
    Area は「正方形の内側から三角形を除いた環」と「三角形の内側」の 2 つ。 *)
Definition sq_emb (p : Point) : QP :=
  match p with
  | 0%nat => (0,0) | 1%nat => (4,0) | 2%nat => (4,4) | 3%nat => (0,4)
  | 4%nat => (1,1) | 5%nat => (3,1) | _ => (2,3) end%Q.
(** 正方形を反時計回りに一周する Circuit と、その逆向き（= outermost） *)
Definition sq_ccw : Circuit := [(0,1);(1,2);(2,3);(3,0)]%nat.
Definition sq_o   : Circuit := [(0,3);(3,2);(2,1);(1,0)]%nat.
Definition tri_ccw : Circuit := [(4,5);(5,6);(6,4)]%nat.
Definition tri_cw  : Circuit := [(4,6);(6,5);(5,4)]%nat.
Definition ring : Area := [sq_ccw; tri_cw].
Definition hole : Area := [tri_ccw].

Example ring_in_ring : area_wind sq_emb ring (1#2, 1#2)%Q = 1 := eq_refl.
Example ring_in_hole : area_wind sq_emb ring (2, 2)%Q = 0 := eq_refl.
Example hole_in_hole : area_wind sq_emb hole (2, 2)%Q = 1 := eq_refl.
Example hole_in_ring : area_wind sq_emb hole (1#2, 1#2)%Q = 0 := eq_refl.
Example outer_in_hole : wind sq_emb sq_o (2, 2)%Q = -1 := eq_refl.
Example outer_outside : wind sq_emb sq_o (5, 2)%Q = 0 := eq_refl.

(** 反例：向きを逆にした Area は内部で -1 になり、emb_area_wind（0 か 1）に反する *)
Example wrong_orientation : area_wind sq_emb [tri_cw] (2, 2)%Q = -1 := eq_refl.
