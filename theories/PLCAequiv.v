(** * PLCA-equivalence と、それによって保たれる性質

    PLCA-equivalence の定義は PLCA2 の PLCAequivalence.v から取り出したもの（論文 Definition 4.1）。
    ここでは
    - 埋め込み（PLCAembedding）は同じ emb のまま PLCA-equivalence で保たれる
    - euler は PLCA-equivalence で保たれる
    を示す。これで「平面である」(PLCAplanar) が PLCA-equivalence で保たれる（論文 Lemma 4.1）。 *)

From Stdlib Require Import QArith ZArith List Permutation Lia Lqa.
From PLCA Require Import Rotate PLCAobject ReplaceCircuit PLCAgeometry PLCAembedding PLCAplanar.
Import ListNotations.

Inductive PLCAequivalence : list Point -> list Line -> list Circuit -> list Area -> Circuit ->
                            list Point -> list Line -> list Circuit -> list Area -> Circuit -> Prop :=
| permutePLCA : forall(P P' : list Point)(L L' : list Line)(C C' : list Circuit)(A A' : list Area)(o : Circuit),
                Permutation P P'
             -> Permutation L L'
             -> Permutation C C'
             -> Permutation A A'
             -> PLCAequivalence P L C A o P' L' C' A' o
| reverseLine : forall(P : list Point)(L : list Line)(C : list Circuit)(A : list Area)(o : Circuit)(l l' : Line),
                eq_ul l l'
             -> PLCAequivalence P (l::L) C A o P (l'::L) C A o
| permuteArea : forall(P : list Point)(L : list Line)(C : list Circuit)(A : list Area)(o : Circuit)(a a' : Area),
                Permutation a a'
             -> PLCAequivalence P L C (a::A) o P L C (a'::A) o
| rotateCircuit : forall(P : list Point)(L : list Line)(C : list Circuit)(A : list Area)(o c c' : Circuit),
                   In c C
                -> c <> o
                -> Rot c c'
                -> PLCAequivalence P L C A o P L (map (replace_circuit c c') C)
                                            (map (map (replace_circuit c c')) A) o
| rotateOutermost : forall(P : list Point)(L : list Line)(C : list Circuit)(A : list Area)(o o' : Circuit),
                     Rot o o'
                  -> PLCAequivalence P L C A o P L (map (replace_circuit o o') C) A o'
| PLCAtrans : forall(P P' P'' : list Point)(L L' L'' : list Line)(C C' C'' : list Circuit)(A A' A'' : list Area)(o o' o'' : Circuit),
              PLCAequivalence P L C A o P' L' C' A' o'
           -> PLCAequivalence P' L' C' A' o' P'' L'' C'' A'' o''
           -> PLCAequivalence P L C A o P'' L'' C'' A'' o''.

(** ** リストの補題 *)

Lemma sumZ_perm {X : Type} (f : X -> Z) (l l' : list X) :
  Permutation l l' -> sumZ f l = sumZ f l'.
Proof. induction 1; unfold sumZ in *; simpl in *; lia. Qed.

Lemma sumZ_ext {X : Type} (f g : X -> Z) (l : list X) :
  (forall x, In x l -> f x = g x) -> sumZ f l = sumZ g l.
Proof.
induction l as [| x l IH]; intro H; unfold sumZ in *; simpl in *; [reflexivity |].
rewrite (H x (or_introl eq_refl)), IH; auto.
Qed.

Lemma sumZ_map {X Y : Type} (f : Y -> Z) (h : X -> Y) (l : list X) :
  sumZ f (map h l) = sumZ (fun x => f (h x)) l.
Proof. induction l; unfold sumZ in *; simpl in *; congruence. Qed.

Lemma Rot_Permutation {X : Type} (l l' : list X) : Rot l l' -> Permutation l l'.
Proof.
induction 1 as [l | l l' a H IH]; [reflexivity |].
eapply Permutation_trans; [exact IH | apply Permutation_cons_append].
Qed.

Lemma replace_circuit_perm (c c' x : Circuit) :
  Rot c c' -> Permutation x (replace_circuit c c' x).
Proof.
intro R; unfold replace_circuit.
destruct (eq_listline_dec c x) as [<- | _]; [now apply Rot_Permutation | reflexivity].
Qed.

(** ** Line の向きの反転 *)

Lemma eq_ul_cases (l1 l2 : Line) : eq_ul l1 l2 <-> l2 = l1 \/ l2 = reverse l1.
Proof.
split.
- intros [l | x y E]; [left | right]; congruence.
- intros [-> | ->]; [apply ul_refl | now apply reverse_ul].
Qed.

Lemma eq_ul_sym (l1 l2 : Line) : eq_ul l1 l2 -> eq_ul l2 l1.
Proof.
rewrite !eq_ul_cases; intros [-> | ->]; [now left | right; now rewrite reverse_reverse].
Qed.

Lemma eq_ul_trans (l1 l2 l3 : Line) : eq_ul l1 l2 -> eq_ul l2 l3 -> eq_ul l1 l3.
Proof.
rewrite !eq_ul_cases; intros [-> | ->] [-> | ->]; auto; left; now rewrite reverse_reverse.
Qed.

Lemma InPL_rev (p : Point) (l : Line) : InPL p (reverse l) <-> InPL p l.
Proof. destruct l; unfold InPL, reverse; simpl; tauto. Qed.

Lemma InPL_eq_ul' (p : Point) (l l' : Line) : eq_ul l l' -> InPL p l -> InPL p l'.
Proof. rewrite eq_ul_cases; intros [-> | ->]; [auto | now rewrite InPL_rev]. Qed.

(** ** 幾何の補題 *)

Lemma on_seg_sym (q a b : QP) : on_seg q a b -> on_seg q b a.
Proof.
unfold on_seg; intros [Hc [Hx Hy]].
assert (E : cross b a q == - cross a b q) by (unfold cross; ring).
repeat split.
- rewrite E, Hc; reflexivity.
- rewrite Qmult_comm; exact Hx.
- rewrite Qmult_comm; exact Hy.
Qed.

Lemma Qle_bool_compat (x x' y y' : Q) : x == x' -> y == y' -> Qle_bool x y = Qle_bool x' y'.
Proof.
intros Ex Ey.
destruct (Qle_bool x y) eqn:E1, (Qle_bool x' y') eqn:E2; auto.
- apply Qle_bool_iff in E1; rewrite Ex, Ey in E1; apply Qle_bool_iff in E1; congruence.
- apply Qle_bool_iff in E2; rewrite <- Ex, <- Ey in E2; apply Qle_bool_iff in E2; congruence.
Qed.

Lemma cross_compat (a b q q' : QP) : QPeq q q' -> cross a b q == cross a b q'.
Proof. intros [E1 E2]; unfold cross; rewrite E1, E2; reflexivity. Qed.

Lemma wind_edge_compat (q q' a b : QP) : QPeq q q' -> wind_edge q a b = wind_edge q' a b.
Proof.
intros Hq; assert (Hc := cross_compat a b q q' Hq); destruct Hq as [E1 E2].
unfold wind_edge, Qltb.
rewrite (Qle_bool_compat (snd a) (snd a) (snd q) (snd q')), (Qle_bool_compat (snd b) (snd b) (snd q) (snd q')),
        (Qle_bool_compat (cross a b q) (cross a b q') 0 0), (Qle_bool_compat 0 0 (cross a b q) (cross a b q'));
  try reflexivity; assumption.
Qed.

Lemma midpoint_sym (a b : QP) : QPeq (midpoint a b) (midpoint b a).
Proof. unfold midpoint, QPeq; simpl; split; field. Qed.

(** ** 埋め込みの移し替え *)

Section Transfer.

Variable emb : Point -> QP.

Lemma on_line_rev (q : QP) (l : Line) : on_line emb q (reverse l) <-> on_line emb q l.
Proof.
destruct l as [x y]; unfold on_line, src, dst, reverse; simpl; split; apply on_seg_sym.
Qed.

Lemma on_line_eq_ul (q : QP) (l l' : Line) : eq_ul l l' -> on_line emb q l -> on_line emb q l'.
Proof. rewrite eq_ul_cases; intros [-> | ->]; [auto | now rewrite on_line_rev]. Qed.

Lemma line_on_area_rev (l : Line) (a : Area) : line_on_area (reverse l) a <-> line_on_area l a.
Proof.
unfold line_on_area; rewrite reverse_reverse; split; intros [c [Hc H]]; exists c; tauto.
Qed.

Lemma line_on_area_eq_ul (l l' : Line) (a : Area) : eq_ul l l' -> line_on_area l a -> line_on_area l' a.
Proof. rewrite eq_ul_cases; intros [-> | ->]; [auto | now rewrite line_on_area_rev]. Qed.

Lemma line_on_circuit_rev (l : Line) (c : Circuit) : line_on_circuit (reverse l) c <-> line_on_circuit l c.
Proof. unfold line_on_circuit; rewrite reverse_reverse; tauto. Qed.

Lemma line_on_circuit_eq_ul (l l' : Line) (c : Circuit) : eq_ul l l' -> line_on_circuit l c -> line_on_circuit l' c.
Proof. rewrite eq_ul_cases; intros [-> | ->]; [auto | now rewrite line_on_circuit_rev]. Qed.

Lemma wind_compat (c : Circuit) (q q' : QP) : QPeq q q' -> wind emb c q = wind emb c q'.
Proof. intro H; apply sumZ_ext; intros; now apply wind_edge_compat. Qed.

Lemma area_wind_compat (a : Area) (q q' : QP) : QPeq q q' -> area_wind emb a q = area_wind emb a q'.
Proof. intro H; apply sumZ_ext; intros; now apply wind_compat. Qed.

Lemma mid_rev (l : Line) :
  QPeq (midpoint (src emb (reverse l)) (dst emb (reverse l))) (midpoint (src emb l) (dst emb l)).
Proof. destruct l; unfold src, dst, reverse; simpl; apply midpoint_sym. Qed.

(** 変換前後の対応 *)
Definition lines_cover (L L' : list Line) : Prop :=
  forall l', In l' L' -> exists l, In l L /\ eq_ul l l'.

Definition area_same (a a' : Area) : Prop :=
  (forall q, area_wind emb a q = area_wind emb a' q) /\
  (forall p, point_on_area p a <-> point_on_area p a') /\
  (forall l, line_on_area l a <-> line_on_area l a').

Definition circuit_same (o o' : Circuit) : Prop :=
  (forall q, wind emb o q = wind emb o' q) /\
  (forall p, point_on_circuit p o <-> point_on_circuit p o') /\
  (forall l, line_on_circuit l o <-> line_on_circuit l o').

Lemma on_drawing_cover (L L' : list Line) (q : QP) :
  lines_cover L L' -> on_drawing L' emb q -> on_drawing L emb q.
Proof.
intros Hc [l' [Hl' Hon]]; destruct (Hc l' Hl') as [l [Hl E]].
exists l; split; [assumption |]. exact (on_line_eq_ul q l' l (eq_ul_sym _ _ E) Hon).
Qed.

Lemma polyline_avoids_cover (L L' : list Line) (q : QP) (qs : list QP) :
  lines_cover L L' -> polyline_avoids L emb q qs -> polyline_avoids L' emb q qs.
Proof.
revert q; induction qs as [| r rs IH]; intros q Hc H; simpl in *; [exact I |].
destruct H as [H1 H2]; split; [| now apply IH].
intros z Hz Hd; apply (H1 z Hz); now apply (on_drawing_cover L L').
Qed.

Lemma embedding_transfer
  (P P' : list Point) (L L' : list Line) (A A' : list Area) (o o' : Circuit) :
  PLCAembedding P L A o emb ->
  (forall p, In p P' -> In p P) ->
  lines_cover L L' -> lines_cover L' L ->
  (forall a', In a' A' -> exists a, In a A /\ area_same a a') ->
  circuit_same o o' ->
  PLCAembedding P' L' A' o' emb.
Proof.
intros E HP HL HL' HA [Ow [Op Ol]].
destruct E as [Einj Epl Ell Eaw Eap Eal Eac Eop Eol].
constructor.
- intros p1 p2 H1 H2; apply Einj; auto.
- intros p l Hp Hl Hon; destruct (HL l Hl) as [l0 [Hl0 E0]].
  apply (InPL_eq_ul' p l0 l E0), Epl; auto.
  exact (on_line_eq_ul _ l l0 (eq_ul_sym _ _ E0) Hon).
- intros l1 l2 q H1 H2 Hne O1 O2.
  destruct (HL l1 H1) as [k1 [K1 E1]], (HL l2 H2) as [k2 [K2 E2]].
  destruct (Ell k1 k2 q K1 K2) as [p [P1 [P2 Pq]]].
  + intro E; apply Hne; eapply eq_ul_trans; [apply eq_ul_sym; exact E1 |].
    eapply eq_ul_trans; [exact E | exact E2].
  + exact (on_line_eq_ul _ l1 k1 (eq_ul_sym _ _ E1) O1).
  + exact (on_line_eq_ul _ l2 k2 (eq_ul_sym _ _ E2) O2).
  + exists p; split; [now apply (InPL_eq_ul' p k1) | split; [now apply (InPL_eq_ul' p k2) | exact Pq]].
- intros a' q Ha' Hq; destruct (HA a' Ha') as [a [Ha [Sw _]]].
  rewrite <- Sw; apply Eaw; auto.
  intro D; apply Hq; now apply (on_drawing_cover L' L).
- intros a' p Ha' Hp Hn; destruct (HA a' Ha') as [a [Ha [Sw [Sp _]]]].
  rewrite <- Sw; apply Eap; auto. now rewrite Sp.
- intros a' l Ha' Hl Hn; destruct (HA a' Ha') as [a [Ha [Sw [_ Sl]]]].
  destruct (HL l Hl) as [l0 [Hl0 E0]].
  rewrite <- Sw.
  assert (Z : area_wind emb a (midpoint (src emb l0) (dst emb l0)) = 0%Z).
  { apply Eal; auto. intro D; apply Hn, Sl. exact (line_on_area_eq_ul l0 l a E0 D). }
  apply eq_ul_cases in E0; destruct E0 as [-> | ->]; [exact Z |].
  rewrite (area_wind_compat a _ _ (mid_rev l0)); exact Z.
- intros a' q1 q2 Ha' [D1 W1] [D2 W2]; destruct (HA a' Ha') as [a [Ha [Sw _]]].
  destruct (Eac a q1 q2 Ha) as [qs Hqs].
  + split; [intro D; apply D1; now apply (on_drawing_cover L' L) | now rewrite Sw].
  + split; [intro D; apply D2; now apply (on_drawing_cover L' L) | now rewrite Sw].
  + exists qs; now apply (polyline_avoids_cover L L').
- intros p Hp Hn; rewrite <- Ow; apply Eop; auto. now rewrite Op.
- intros l Hl Hn; destruct (HL l Hl) as [l0 [Hl0 E0]]; rewrite <- Ow.
  assert (Z : wind emb o (midpoint (src emb l0) (dst emb l0)) = (-1)%Z).
  { apply Eol; auto. intro D; apply Hn, Ol. exact (line_on_circuit_eq_ul l0 l o E0 D). }
  apply eq_ul_cases in E0; destruct E0 as [-> | ->]; [exact Z |].
  rewrite (wind_compat o _ _ (mid_rev l0)); exact Z.
Qed.

(** 各 Circuit を、辺の並べ替えになっている Circuit に置き換えても Area は同じ *)
Lemma area_same_map (f : Circuit -> Circuit) (a : Area) :
  (forall x, In x a -> Permutation x (f x)) -> area_same a (map f a).
Proof.
intro Hf; split; [| split].
- intro q; unfold area_wind; rewrite sumZ_map; apply sumZ_ext.
  intros x Hx; unfold wind; apply sumZ_perm, Hf, Hx.
- intro p; unfold point_on_area; split.
  + intros [c [l [Hc [Hl Hp]]]]; exists (f c), l; repeat split; auto.
    * now apply in_map.
    * eapply Permutation_in; [apply Hf, Hc | exact Hl].
  + intros [c [l [Hc [Hl Hp]]]]; apply in_map_iff in Hc; destruct Hc as [x [<- Hx]].
    exists x, l; repeat split; auto. eapply Permutation_in; [apply Permutation_sym, Hf, Hx | exact Hl].
- intro l; unfold line_on_area; split.
  + intros [c [Hc Hl]]; exists (f c); split; [now apply in_map |].
    destruct Hl; [left | right]; (eapply Permutation_in; [apply Hf, Hc | assumption]).
  + intros [c [Hc Hl]]; apply in_map_iff in Hc; destruct Hc as [x [<- Hx]].
    exists x; split; auto.
    destruct Hl; [left | right]; (eapply Permutation_in; [apply Permutation_sym, Hf, Hx | assumption]).
Qed.

Lemma area_same_perm (a a' : Area) : Permutation a a' -> area_same a a'.
Proof.
intro H; assert (H' := Permutation_sym H); split; [| split].
- intro q; unfold area_wind; now apply sumZ_perm.
- intro p; unfold point_on_area; split; intros [c [l [Hc Hl]]]; exists c, l; split; auto.
  + exact (Permutation_in c H Hc).
  + exact (Permutation_in c H' Hc).
- intro l; unfold line_on_area; split; intros [c [Hc Hl]]; exists c; split; auto.
  + exact (Permutation_in c H Hc).
  + exact (Permutation_in c H' Hc).
Qed.

Lemma area_same_refl (a : Area) : area_same a a.
Proof. apply area_same_perm; reflexivity. Qed.

Lemma circuit_same_perm (o o' : Circuit) : Permutation o o' -> circuit_same o o'.
Proof.
intro H; assert (H' := Permutation_sym H); split; [| split].
- intro q; unfold wind; now apply sumZ_perm.
- intro p; unfold point_on_circuit; split; intros [l [Hl Hp]]; exists l; split; auto.
  + exact (Permutation_in l H Hl).
  + exact (Permutation_in l H' Hl).
- intro l; unfold line_on_circuit; split; intros [Hl | Hl].
  + left; exact (Permutation_in _ H Hl).
  + right; exact (Permutation_in _ H Hl).
  + left; exact (Permutation_in _ H' Hl).
  + right; exact (Permutation_in _ H' Hl).
Qed.

Lemma lines_cover_refl (L : list Line) : lines_cover L L.
Proof. intros l Hl; exists l; split; [exact Hl | apply ul_refl]. Qed.

(** 論文 Lemma 4.1 の埋め込み版：PLCA-equivalence は埋め込みを（同じ emb のまま）保つ *)
Theorem PLCAeq_embedding :
  forall P L C A o P' L' C' A' o',
  PLCAequivalence P L C A o P' L' C' A' o' ->
  PLCAembedding P L A o emb -> PLCAembedding P' L' A' o' emb.
Proof.
intros P L C A o P' L' C' A' o' Heq.
induction Heq as
  [ P P' L L' C C' A A' o PermP PermL PermC PermA
  | P L C A o l l' E
  | P L C A o a a' PermA
  | P L C A o c c' Hc Hco R
  | P L C A o o' R
  | P P' P'' L L' L'' C C' C'' A A' A'' o o' o'' H1 IH1 H2 IH2 ]; intro Emb.
- apply (embedding_transfer P P' L L' A A' o o Emb).
  + intros p Hp; eapply Permutation_in; [apply Permutation_sym, PermP | exact Hp].
  + intros l Hl; exists l; split; [eapply Permutation_in; [apply Permutation_sym, PermL | exact Hl] | apply ul_refl].
  + intros l Hl; exists l; split; [eapply Permutation_in; [exact PermL | exact Hl] | apply ul_refl].
  + intros a Ha; exists a; split; [eapply Permutation_in; [apply Permutation_sym, PermA | exact Ha] | apply area_same_refl].
  + apply circuit_same_perm; reflexivity.
- apply (embedding_transfer P P (l :: L) (l' :: L) A A o o Emb); auto.
  + intros k [<- | Hk]; [exists l; split; [left; reflexivity | exact E] | exists k; split; [right; exact Hk | apply ul_refl]].
  + intros k [<- | Hk]; [exists l'; split; [left; reflexivity | now apply eq_ul_sym] | exists k; split; [right; exact Hk | apply ul_refl]].
  + intros b Hb; exists b; split; [exact Hb | apply area_same_refl].
  + apply circuit_same_perm; reflexivity.
- apply (embedding_transfer P P L L (a :: A) (a' :: A) o o Emb); auto using lines_cover_refl.
  + intros b [<- | Hb]; [exists a; split; [left; reflexivity | now apply area_same_perm] |
                          exists b; split; [right; exact Hb | apply area_same_refl]].
  + apply circuit_same_perm; reflexivity.
- apply (embedding_transfer P P L L A (map (map (replace_circuit c c')) A) o o Emb); auto using lines_cover_refl.
  + intros b Hb; apply in_map_iff in Hb; destruct Hb as [a [<- Ha]].
    exists a; split; [exact Ha |]. apply area_same_map; intros; now apply replace_circuit_perm.
  + apply circuit_same_perm; reflexivity.
- apply (embedding_transfer P P L L A A o o' Emb); auto using lines_cover_refl.
  + intros b Hb; exists b; split; [exact Hb | apply area_same_refl].
  + now apply circuit_same_perm, Rot_Permutation.
- auto.
Qed.

End Transfer.

(** 論文 Lemma 4.1：平面性は PLCA-equivalence で保たれる *)
Theorem PLCAeq_planar :
  forall P L C A o P' L' C' A' o',
  PLCAequivalence P L C A o P' L' C' A' o' ->
  PLCAplanar P L C A o -> PLCAplanar P' L' C' A' o'.
Proof.
intros P L C A o P' L' C' A' o' Heq [emb E].
exists emb; exact (PLCAeq_embedding emb _ _ _ _ _ _ _ _ _ _ Heq E).
Qed.

(** euler も PLCA-equivalence で保たれる *)
Theorem PLCAeq_euler :
  forall P L C A o P' L' C' A' o',
  PLCAequivalence P L C A o P' L' C' A' o' ->
  PLCAeuler P L C A -> PLCAeuler P' L' C' A'.
Proof.
intros P L C A o P' L' C' A' o' Heq; unfold PLCAeuler.
induction Heq; simpl; rewrite ?length_map; auto.
- rewrite <- (Permutation_length H), <- (Permutation_length H0),
          <- (Permutation_length H1), <- (Permutation_length H2); auto.
Qed.

(** ** 頂点条件も PLCA-equivalence で保たれる *)

From PLCA Require Import PLCAvertex.
From Stdlib Require Import Relations.

Lemma vertex_transfer (P P' : list Point) (L L' : list Line) (C C' : list Circuit) :
  PLCAvertex P L C ->
  (forall p, In p P' -> In p P) ->
  (forall d, LIn d L' -> LIn d L) ->
  (forall d d', next_around C d d' -> next_around C' d d') ->
  PLCAvertex P' L' C'.
Proof.
intros V HP HL HC p d d' Hp [Hd HdL] [Hd' HdL'].
apply (crt_mono (next_around C)); [intros x y H; apply rt_step, HC, H |].
apply (V p); auto; split; auto.
Qed.

Lemma LIn_perm (d : Line) (L L' : list Line) : Permutation L L' -> LIn d L -> LIn d L'.
Proof.
intros Hp H; apply LIn_cases in H; destruct H as [H | H].
- apply In_LIn, (Permutation_in _ Hp H).
- apply In_LIn_rev, (Permutation_in _ Hp H).
Qed.

Lemma next_around_replace (C : list Circuit) (c c' : Circuit) (d d' : Line) :
  Rot c c' -> next_around C d d' -> next_around (map (replace_circuit c c') C) d d'.
Proof.
intros R [c0 [H0 N0]]; exists (replace_circuit c c' c0); split; [now apply in_map |].
unfold replace_circuit; destruct (eq_listline_dec c c0) as [<- | _]; [exact (cyc_next_Rot _ _ _ _ R N0) | exact N0].
Qed.

Theorem PLCAeq_vertex :
  forall P L C A o P' L' C' A' o',
  PLCAequivalence P L C A o P' L' C' A' o' ->
  PLCAvertex P L C -> PLCAvertex P' L' C'.
Proof.
intros P L C A o P' L' C' A' o' Heq.
induction Heq as
  [ P P' L L' C C' A A' o PermP PermL PermC PermA
  | P L C A o l l' E
  | P L C A o a a' PermA
  | P L C A o c c' Hc Hco R
  | P L C A o o' R
  | P P' P'' L L' L'' C C' C'' A A' A'' o o' o'' H1 IH1 H2 IH2 ]; intro V.
- apply (vertex_transfer P P' L L' C C' V).
  + intros p Hp; exact (Permutation_in _ (Permutation_sym PermP) Hp).
  + intros d Hd; exact (LIn_perm d L' L (Permutation_sym PermL) Hd).
  + intros d d' [c0 [H0 N0]]; exists c0; split; [exact (Permutation_in _ PermC H0) | exact N0].
- apply (vertex_transfer P P (l :: L) (l' :: L) C C V); auto.
  intros d Hd; unfold LIn in *; simpl in *; destruct Hd as [Hd | Hd]; [left | right; exact Hd].
  eapply eq_ul_trans; [exact Hd | apply eq_ul_sym; exact E].
- exact V.
- apply (vertex_transfer P P L L C _ V); auto. intros d d' N; now apply next_around_replace.
- apply (vertex_transfer P P L L C _ V); auto. intros d d' N; now apply next_around_replace.
- auto.
Qed.
