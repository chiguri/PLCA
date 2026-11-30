(** * PLCA 式の平面への埋め込みと「平面である」ことの定義

    埋め込み [emb : Point -> QP] は各 Point を有理数平面の点に送り、
    各 Line を両端点の像を結ぶ線分として描く。

    向きの約束：Area は、それを囲む各 Circuit の「左側」にある。
    したがって Area の外周は反時計回り（内側で巻き数 +1）、穴の周は時計回り。
    outermost は外周 Area の Circuit の逆向きなので時計回りで、内側の巻き数は -1。
    （論文 図6：A = [[(p2,p1),(p1,p0),(p0,p2)]]、o = [(p0,p1),(p1,p2),(p2,p0)]。）
    鏡像をとれば向きは反転するので、この約束で一般性は失われない。 *)

From Stdlib Require Import QArith ZArith List.
From PLCA Require Import PLCAobject PLCAgeometry.
Import ListNotations.

(** リストの各要素の値の和 *)
Definition sumZ {X : Type} (f : X -> Z) (l : list X) : Z :=
  fold_right (fun x z => (f x + z)%Z) 0%Z l.

Section Embedding.

Variable P : list Point.
Variable L : list Line.
Variable C : list Circuit.
Variable A : list Area.
Variable outermost : Circuit.

Variable emb : Point -> QP.

(** Line の像（線分の両端） *)
Definition src (l : Line) : QP := emb (fst l).
Definition dst (l : Line) : QP := emb (snd l).

Definition on_line (q : QP) (l : Line) : Prop := on_seg q (src l) (dst l).

(** q が図形（いずれかの Line の線分。Point はすべて Line の端点なのでこれに含まれる）の上にある *)
Definition on_drawing (q : QP) : Prop := exists l : Line, In l L /\ on_line q l.

(** Circuit の巻き数。Circuit は有向辺の列 = 有向閉折れ線。 *)
Definition wind (c : Circuit) (q : QP) : Z :=
  sumZ (fun l => wind_edge q (src l) (dst l)) c.

(** Area の巻き数：それを囲む全 Circuit の巻き数の和。
    Area の内部で 1、穴の中と外側で 0 になるのが期待される形。 *)
Definition area_wind (a : Area) (q : QP) : Z :=
  sumZ (fun c => wind c q) a.

(** Area a の領域：図形の上になく、巻き数が 1 の点 *)
Definition in_area (a : Area) (q : QP) : Prop :=
  ~ on_drawing q /\ area_wind a q = 1%Z.

(** q から順に qs の点を折れ線でたどり、その途中で図形に触れない *)
Fixpoint polyline_avoids (q : QP) (qs : list QP) : Prop :=
  match qs with
  | [] => True
  | r :: rs => (forall z, on_seg z q r -> ~ on_drawing z) /\ polyline_avoids r rs
  end.

(** Point p / Line l が Area a / Circuit c の境界に現れる *)
Definition point_on_area (p : Point) (a : Area) : Prop :=
  exists c l, In c a /\ In l c /\ InPL p l.
Definition line_on_area (l : Line) (a : Area) : Prop :=
  exists c, In c a /\ (In l c \/ In (reverse l) c).
Definition point_on_circuit (p : Point) (c : Circuit) : Prop :=
  exists l, In l c /\ InPL p l.
Definition line_on_circuit (l : Line) (c : Circuit) : Prop :=
  In l c \/ In (reverse l) c.

(** ** 埋め込みの条件 *)
Record PLCAembedding : Prop := {
  (** 異なる Point は異なる場所へ *)
  emb_injective :
    forall p1 p2, In p1 P -> In p2 P -> QPeq (emb p1) (emb p2) -> p1 = p2;
  (** Point が Line に乗るのは、その Line の端点であるときだけ *)
  emb_point_line :
    forall p l, In p P -> In l L -> on_line (emb p) l -> InPL p l;
  (** 異なる Line の共有点は、両方の端点である共通の Point に限る（交差・重なりなし） *)
  emb_line_line :
    forall l1 l2 q, In l1 L -> In l2 L -> ~ eq_ul l1 l2 ->
      on_line q l1 -> on_line q l2 ->
      exists p, InPL p l1 /\ InPL p l2 /\ QPeq q (emb p);
  (** Area の巻き数は図形の外では 0 か 1（Area が各 Circuit の左側にある） *)
  emb_area_wind :
    forall a q, In a A -> ~ on_drawing q -> area_wind a q = 0%Z \/ area_wind a q = 1%Z;
  (** Area の領域の中に、境界以外の Point が浮いていない *)
  emb_area_point :
    forall a p, In a A -> In p P -> ~ point_on_area p a -> area_wind a (emb p) = 0%Z;
  (** Area の領域の中に、境界以外の Line が浮いていない（線分は他と交わらないので中点で判定すれば足りる） *)
  emb_area_line :
    forall a l, In a A -> In l L -> ~ line_on_area l a ->
      area_wind a (midpoint (src l) (dst l)) = 0%Z;
  (** Area の領域はひとつながり（図形に触れない折れ線で結べる） *)
  emb_area_connected :
    forall a q1 q2, In a A -> in_area a q1 -> in_area a q2 ->
      exists qs, polyline_avoids q1 (qs ++ [q2]);
  (** outermost の外側に Point がない *)
  emb_outer_point :
    forall p, In p P -> ~ point_on_circuit p outermost -> wind outermost (emb p) = (-1)%Z;
  (** outermost の外側に Line がない *)
  emb_outer_line :
    forall l, In l L -> ~ line_on_circuit l outermost ->
      wind outermost (midpoint (src l) (dst l)) = (-1)%Z
}.

End Embedding.

(** PLCA 式が平面である：条件を満たす埋め込みが存在する *)
Definition PLCAplanar (P : list Point) (L : list Line) (C : list Circuit) (A : list Area)
  (o : Circuit) : Prop :=
  exists emb : Point -> QP, PLCAembedding P L A o emb.
