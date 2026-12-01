(** * B の段階 4：外した式の条件

    ここでは、耳を外して両側をつないだ Circuit m = U ++ W が閉じた trail で長さ 3 以上であることなど、
    外した式 X' の constraints に関わる補題を置く。 *)

From Stdlib Require Import List Relations Lia Permutation Arith.
From PLCA Require Import EqIn Rotate PLCAobject PLCAtrail PLCAvertex Graph MapEuler Split Ear Components.
From PLCA Require Import EarDelete EarFace Removable.
Import ListNotations.

(** 向きを無視して同じ Line を 2 度通らない walk は trail *)
Lemma walk_trail (x y : Point) (ll : list Line) :
  walk x ll y ->
  (forall A B d e, ll = A ++ d :: B -> In e (A ++ B) -> ~ eq_ul e d) ->
  (forall d, In d ll -> fst d <> snd d) ->
  exists pl, trail x y pl ll.
Proof.
revert x; induction ll as [| d ll IH]; intros x W Dist NL; simpl in W.
- subst; exists [y]; constructor.
- destruct W as [Ed W].
  destruct (IH (snd d) W) as [pl T].
  + intros A B d' e E He; apply (Dist (d :: A) B d' e); [rewrite E; reflexivity | simpl; now right].
  + intros d' H; apply NL; now right.
  + exists (x :: pl). destruct d as [a b]; simpl in *; subst a.
    constructor; [exact T | intro E; apply (NL (x, b) (or_introl eq_refl)); simpl; congruence |].
    intro HL; apply LIn_cases in HL; destruct HL as [HL | HL].
    * apply (Dist [] ll (x, b) (x, b) eq_refl HL); constructor.
    * apply (Dist [] ll (x, b) (reverse (x, b)) eq_refl HL); constructor 2; reflexivity.
Qed.

Section Merged.

Variables (P : list Point) (L : list Line) (C : list Circuit).
Hypothesis M : MapOK P L C.
Hypothesis TS : two_sided C.
Variables (y z : Point) (F U W : list Line) (n1 n2 : Circuit).
Hypothesis D : ear_data P L C y z F U W n1 n2.

Local Notation m := (U ++ W).

Lemma in_n1' (x : Line) : In x U -> In x n1.
Proof. intro H; apply (RotIn_r _ _ _ (in_or_app _ _ _ (or_intror H)) (ed_R1 _ _ _ _ _ _ _ _ _ _ D)). Qed.
Lemma in_n2' (x : Line) : In x W -> In x n2.
Proof. intro H; apply (RotIn_r _ _ _ (in_or_app _ _ _ (or_intror H)) (ed_R2 _ _ _ _ _ _ _ _ _ _ D)). Qed.

(** m の中の 2 本は、向きを無視しても異なる *)
Lemma m_distinct : forall A B d e, m = A ++ d :: B -> In e (A ++ B) -> ~ eq_ul e d.
Proof.
assert (Mk := ed_map _ _ _ _ _ _ _ _ _ _ D).
assert (Hm : In m (C' C U W n1 n2)) by (left; reflexivity).
assert (NDm := mo_nodupc _ _ _ Mk m Hm).
intros A B d e E He U'.
apply eq_ul_cases in U'; destruct U' as [Eq | Eq].
- subst e. rewrite E in NDm. apply NoDup_remove_2 in NDm. exact (NDm He).
- (* e = reverse d *)
  assert (Hd : In d m) by (rewrite E; apply in_or_app; right; now left).
  assert (He' : In e m) by (rewrite E; apply in_app_or in He; apply in_or_app; destruct He; [now left | right; now right]).
  assert (Ed : e = reverse d) by (rewrite Eq, reverse_reverse'; reflexivity).
  apply in_app_or in Hd, He'.
  destruct Hd as [Hd | Hd], He' as [He' | He'].
  + apply (TS n1 d (ed_n1 _ _ _ _ _ _ _ _ _ _ D) (in_n1' d Hd)); rewrite <- Ed; exact (in_n1' e He').
  + apply (ed_share _ _ _ _ _ _ _ _ _ _ D d Hd); rewrite <- Ed; exact He'.
  + apply (ed_share _ _ _ _ _ _ _ _ _ _ D e He'); rewrite Ed, reverse_reverse'; exact Hd.
  + apply (TS n2 d (ed_n2 _ _ _ _ _ _ _ _ _ _ D) (in_n2' d Hd)); rewrite <- Ed; exact (in_n2' e He').
Qed.

Lemma m_closed_walk : exists x, walk x m x.
Proof.
assert (Mk := ed_map _ _ _ _ _ _ _ _ _ _ D).
assert (Hm : In m (C' C U W n1 n2)) by (left; reflexivity).
destruct (list_case m) as [E | [d [X E]]]; [exfalso; exact (ed_UW _ _ _ _ _ _ _ _ _ _ D E) |].
exists (fst d); rewrite E; split; [reflexivity |].
apply (closed_rest_walk m); [intros u v H; exact (mo_closed _ _ _ Mk m u v Hm H) | rewrite E; constructor |].
intro EX; assert (Le := mo_len _ _ _ Mk m Hm); rewrite E, EX in Le; simpl in Le; lia.
Qed.

Theorem m_trail : (exists x pl, trail x x pl m) /\ 3 <= length m.
Proof.
assert (Mk := ed_map _ _ _ _ _ _ _ _ _ _ D).
assert (Hm : In m (C' C U W n1 n2)) by (left; reflexivity).
assert (NL : forall d, In d m -> fst d <> snd d).
{ intros d Hd; assert (HL := mo_CL _ _ _ Mk m d Hm Hd).
  apply LIn_cases in HL; destruct HL as [HL | HL]; [exact (mo_noloop _ _ _ Mk d HL) |].
  assert (N := mo_noloop _ _ _ Mk _ HL); destruct d; unfold reverse in N; simpl in *; congruence. }
destruct m_closed_walk as [x Wx].
split; [destruct (walk_trail x x m Wx m_distinct NL) as [pl T]; exists x, pl; exact T |].
assert (Le := mo_len _ _ _ Mk m Hm).
destruct m as [| d1 [| d2 [| d3 r]]] eqn:Em; simpl in Le |- *; try lia.
exfalso. destruct Wx as [E1 [E2 E3]]; simpl in E3.
apply (m_distinct [d1] [] d2 d1 ltac:(rewrite Em; reflexivity) ltac:(now left)).
apply eq_ul_cases; right; destruct d1, d2; unfold reverse; simpl in *; subst; reflexivity.
Qed.

End Merged.

(** ** 同じ Area の異なる Circuit は別の成分にある（H に重複辺がない） *)

From PLCA Require Import PLCAconstraints PLCAconsistency PLCAplanar.

Section SameArea.

Variables (P : list Point) (L : list Line) (C : list Circuit) (A : list Area) (o : Circuit).
Hypothesis CT : PLCAconstraints L C A o.
Hypothesis CS : PLCAconsistency P L C A o.
Hypothesis VX : PLCAvertex P L C.
Hypothesis CN : PLCAconnected P L C A.
Hypothesis EU : PLCAeuler P L C A.

Theorem same_area_comp (a : Area) (c1 c2 : Circuit) :
  In a A -> In c1 a -> In c2 a -> c1 <> c2 -> rep P L (cpt c1) <> rep P L (cpt c2).
Proof.
intros Ha I1 I2 Ne Er.
assert (CS' := CS); destruct CS' as (PL & LP & LC & CL & CA & AC & O1 & O2 & CC & AA & DP & DL & DC & DA).
set (K := remove eq_listline_dec c2 (remove eq_listline_dec o C)).
assert (Hc1 : In c1 C) by exact (AC c1 a Ha I1).
assert (N1 : c1 <> o) by (intros ->; exact (o_not_in_area P L C A o CS a Ha I1)).
assert (N2 : c2 <> o) by (intros ->; exact (o_not_in_area P L C A o CS a Ha I2)).
assert (Hc2 : In c2 C) by exact (AC c2 a Ha I2).
assert (E12 : edgef P L A c2 = edgef P L A c1).
{ unfold edgef; rewrite Er, (area_of_spec P L C A o CS a c1 Ha I1), (area_of_spec P L C A o CS a c2 Ha I2); reflexivity. }
assert (Le := H_bound P L C A o CT CS K).
assert (LK : S (length K) = length (remove eq_listline_dec o C)).
{ apply remove_length_in; [apply NoDup_remove_gen, (NoDup_C P L C A o CS) | apply in_in_remove; assumption]. }
assert (LC' : S (length (remove eq_listline_dec o C)) = length C) by exact (remove_length_in eq_listline_dec o C (NoDup_C P L C A o CS) O1).
destruct (euler_tight P L C A o CT CS VX CN EU) as [Ek _].
assert (Le' : length (R P L) + length A <= S (length K)).
{ apply Le.
  - intros c Hc; unfold K in Hc; apply in_remove in Hc; destruct Hc as [Hc _]; apply in_remove in Hc; tauto.
  - intros v w Hv Hw. apply (gconn_mono (EH P L C A o)); [| exact (H_conn P L C A o CT CS CN v w Hv Hw)].
    intros e He; unfold EH in He; apply in_map_iff in He; destruct He as [c [<- Hc]].
    destruct (eq_listline_dec c c2) as [-> | Nc].
    + change (inl (rep P L (cpt c2)), inr (area_of A c2)) with (edgef P L A c2); rewrite E12.
      apply in_map; unfold K; apply in_in_remove; [exact Ne | apply in_in_remove; assumption].
    + change (inl (rep P L (cpt c)), inr (area_of A c)) with (edgef P L A c).
      apply in_map; unfold K; apply in_in_remove; assumption. }
unfold Circuit, Line, Point in *; lia.
Qed.

End SameArea.

(** ** 式全体が PreMap を満たす *)

Section Global.

Variables (P : list Point) (L : list Line) (C : list Circuit) (A : list Area) (o : Circuit).
Hypothesis CT : PLCAconstraints L C A o.
Hypothesis CS : PLCAconsistency P L C A o.
Hypothesis VX : PLCAvertex P L C.

Theorem plca_premap : PreMap P L C.
Proof.
assert (CS' := CS); destruct CS' as (PL & LP & LC & CL & CA & AC & O1 & O2 & CC & AA & DP & DL & DC & DA).
assert (CT' := CT); destruct CT' as (LT & CTc & AT & OT).
constructor.
- exact LP.
- exact PL.
- intros d Hd; destruct (LC d Hd) as [c [I H]]; exists c; tauto.
- intros c d Hc Hd; exact (CL d c Hc Hd).
- intros c1 c2 d H1 H2 I1 I2; exact (CC d c1 c2 H1 H2 I1 I2).
- intros c Hc; destruct (circ_trail L C A o CT c Hc) as [x [pl [T _]]]; exact (trail_NoDup T).
- intros c Hc; destruct (circ_trail L C A o CT c Hc) as [x [pl [_ Le]]]; lia.
- exact (circ_closed L C A o CT).
- exact (NoDup_P P L C A o CS).
- exact (NoDup_L P L C A o CS).
- exact (ul_L P L C A o CS).
- exact (NoDup_C P L C A o CS).
- exact LT.
- exact VX.
Qed.

(** 成分の耳の途中の点に触れる Line は、式全体で見ても F のものだけ *)
Lemma global_out (r : Point) (F : list Line) :
  (forall d, In d F -> LIn d (Lr P L r)) ->
  (forall p, In p (tl (map fst F)) -> forall l, In l (Lr P L r) -> InPL p l -> LIn l F) ->
  forall p, In p (tl (map fst F)) -> forall l, In l L -> InPL p l -> LIn l F.
Proof.
intros FL Out p Hp l Hl Hpl. apply (Out p Hp l); [| exact Hpl].
assert (Rp : rep P L p = r).
{ destruct F as [| f F']; [destruct Hp |]; simpl in Hp; apply in_map_iff in Hp; destruct Hp as [f' [<- Hf']].
  exact (proj2 (proj1 (LIn_Lr P L C A o CS r f') (FL f' (or_intror Hf')))). }
apply In_Lr; split; [exact Hl |].
destruct Hpl as [<- | <-]; [exact Rp | rewrite <- (line_rep P L C A o CS l (In_LIn _ _ Hl)); exact Rp].
Qed.

End Global.
