(** 平面性定理 (論文 Theorem 5.1) が依存する公理の確認用。
    rocq c -Q theories PLCA Assumptions.v *)
From PLCA Require Import PLCAplanar IPLCAplanarity.

(* 期待値: Closed under the global context *)
Print Assumptions IPLCA_satisfies_planarity_condition.

(* 期待値: Closed under the global context（目標2を仮定として受け取る形にしたため） *)
Print Assumptions IPLCA_is_planar.

(* 論文 Lemma 4.1：平面性（埋め込みの存在）と euler は PLCA-equivalence で保たれる。期待値: Closed *)
From PLCA Require Import PLCAequiv.
Print Assumptions PLCAeq_planar.
Print Assumptions PLCAeq_euler.

(* 帰納的 PLCA は頂点条件を満たす（2026-12-01 追加）。期待値: Closed *)
From PLCA Require Import IPLCAvertex.
Print Assumptions IPLCA_vertex.

(* 頂点条件も PLCA-equivalence で保たれる。期待値: Closed *)
Print Assumptions PLCAeq_vertex.

(* 組合せ地図のオイラー標数：頂点条件をもつ連結な地図で |P| + |C| <= |L| + 2。期待値: Closed *)
From PLCA Require Import MapEuler.
Print Assumptions map_euler.

(* B の段階 2：連結成分に分けて、つねに |P| + 2|A| <= |L| + |C|。
   euler が成り立てば、成分と Area を結ぶグラフ H は木で、各成分は球面。期待値: Closed *)
From PLCA Require Import Components.
Print Assumptions PLCA_euler_le.
Print Assumptions euler_tight.

(* B の段階 3 前半：最も深い成分（単独でない Circuit がちょうど 1 つの成分）が存在する。期待値: Closed *)
From PLCA Require Import Deepest.
Print Assumptions deepest.

(* 球面（|P| + |C| = |L| + 2 の連結な地図）では、両側が同じ Circuit の Line は橋。期待値: Closed *)
From PLCA Require Import Split.
Print Assumptions same_face_bridge.

(* グラフの耳分解：連結で橋のない G と H ⊆ G に対し、最後の耳がある。期待値: Closed *)
From PLCA Require Import Ear.
Print Assumptions last_ear.

(* 耳を外した地図は MapOK を満たし、χ は変わらない。期待値: Closed *)
From PLCA Require Import EarDelete.
Print Assumptions ear_delete_ok.
Print Assumptions ear_delete_pre.
Print Assumptions ear_delete_sphere.

(* 最後の耳を地図に当てはめる：両側の Circuit は耳だけを共有し、外した地図も球面。期待値: Closed *)
From PLCA Require Import EarFace.
Print Assumptions map_ear.
Print Assumptions ear_of_map.

(* 球面で two_sided な地図と面 c0：c0 でない側をもつ耳があるか、単純閉路（面は g とその逆の 2 つ）。期待値: Closed *)
From PLCA Require Import Removable.
Print Assumptions map_cases.

(* B の段階 3 のまとめ：条件と euler を満たす PLCA の最も深い成分に、外せる部分（耳か単純閉路）がある。期待値: Closed *)
From PLCA Require Import Stage3.
Print Assumptions stage3.

(* B の段階 4：耳を外した式も平面性条件（constraints・consistency・vertex・connected・euler）を満たす。期待値: Closed *)
From PLCA Require Import Reduce ReduceLoop.
Print Assumptions reduce_condition.
Print Assumptions reduce_loop_condition.

(* B の段階 4：耳・閉路を足し戻すと元の式と ≈'（PLCAeq2）。期待値: Closed *)
From PLCA Require Import ReAddBase ReAdd ReAddLoop.
Print Assumptions extract.
Print Assumptions readd_path.
Print Assumptions readd_inline.
Print Assumptions readd_path_rev.
Print Assumptions readd_inline_rev.
Print Assumptions readd_loop.
Print Assumptions base_loop.

(* B のまとめ：平面性の条件を満たす PLCA 式は、I で作れる式と ≈'（PLCAeq2）の意味で等しい。期待値: Closed *)
From PLCA Require Import Realize.
Print Assumptions PLCA_realizable.
