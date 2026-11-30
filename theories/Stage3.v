(** * B の段階 3 のまとめ：PLCA の最も深い成分に外せる部分がある

    条件と euler を満たす PLCA には、成分 r と、その成分の単独でない唯一の Circuit c0 があって、
    成分の地図（Pr r, Lr r, Cr r）について [map_cases] の結論が c0 に対して成り立つ。
    outermost がこの成分にあれば c0 = outermost。 *)

From Stdlib Require Import List Arith Lia.
From PLCA Require Import EqIn Rotate PLCAobject PLCAtrail PLCAconstraints PLCAconsistency.
From PLCA Require Import PLCAvertex PLCAplanar Graph MapEuler Components Deepest EarFace Removable.
Import ListNotations.

(** trail は l と reverse l を両方含まない *)
Lemma trail_two_sided {x y : Point} {pl : list Point} {ll : list Line} :
  trail x y pl ll -> forall d, In d ll -> ~ In (reverse d) ll.
Proof.
induction 1 as [p | p1 p2 p3 pl ll T IH N NL]; intros d Hd Hr; [destruct Hd |].
destruct Hd as [<- | Hd], Hr as [Er | Hr].
- unfold reverse in Er; simpl in Er; injection Er; intros; congruence.
- apply NL, (In_LIn_eq_ul _ (reverse (p3, p2)) _ Hr); constructor 2; reflexivity.
- apply NL, (In_LIn_eq_ul _ d _ Hd); rewrite <- (reverse_reverse' d), <- Er; constructor 2; reflexivity.
- exact (IH d Hd Hr).
Qed.

Section Stage3.

Variables (P : list Point) (L : list Line) (C : list Circuit) (A : list Area) (o : Circuit).
Hypothesis CT : PLCAconstraints L C A o.
Hypothesis CS : PLCAconsistency P L C A o.
Hypothesis VX : PLCAvertex P L C.
Hypothesis CN : PLCAconnected P L C A.
Hypothesis EU : PLCAeuler P L C A.

Lemma C_two_sided : two_sided C.
Proof.
intros c d Hc Hd; destruct CT as (_ & CTc & _); destruct (CTc c Hc) as [[x [pl T]] _].
exact (trail_two_sided T d Hd).
Qed.

Lemma Cr_two_sided (r : Point) : two_sided (Cr P L C r).
Proof. intros c d Hc; apply In_Cr in Hc; exact (C_two_sided c d (proj1 Hc)). Qed.

Theorem stage3 : exists r c0,
  In r (R P L) /\ In c0 (Cr P L C r) /\ ~ sole A c0 /\
  (forall c, In c (Cr P L C r) -> c <> c0 -> sole A c) /\
  (In o (Cr P L C r) -> c0 = o) /\
  ((exists y z F U W n1 n2, ear_data (Pr P L r) (Lr P L r) (Cr P L C r) y z F U W n1 n2 /\
      ((n1 <> c0 /\ n2 <> c0) \/ (n1 = c0 /\ W = []) \/ (n2 = c0 /\ U = []))) \/
   (exists g, In g (Cr P L C r) /\ g <> c0 /\ (forall c, In c (Cr P L C r) -> c = c0 \/ c = g) /\
      NoDup (map fst g) /\ Rot c0 (reverse_linelist g) /\ (forall l, In l (Lr P L r) -> LIn l g) /\
      length (Pr P L r) = length (Lr P L r))).
Proof.
destruct (deepest P L C A o CT CS VX CN EU) as [r [Hr Nr]].
unfold N in Nr.
destruct (filter (fun c => negb (sole_b A c)) (Cr P L C r)) as [| c0 [| c1 l]] eqn:Ef; simpl in Nr; try discriminate.
assert (Hc0 : In c0 (filter (fun c => negb (sole_b A c)) (Cr P L C r))) by (rewrite Ef; now left).
apply filter_In in Hc0; destruct Hc0 as [Hc0 Ns].
assert (NS : ~ sole A c0) by (intro S; apply sole_b_iff in S; rewrite S in Ns; discriminate).
assert (Others : forall c, In c (Cr P L C r) -> c <> c0 -> sole A c).
{ intros c Hc Nc; apply sole_b_iff; destruct (sole_b A c) eqn:Sc; [reflexivity | exfalso].
  assert (I : In c (filter (fun c => negb (sole_b A c)) (Cr P L C r))) by (apply filter_In; rewrite Sc; tauto).
  rewrite Ef in I; destruct I as [E | []]; congruence. }
exists r, c0; split; [exact Hr |]; split; [exact Hc0 |]; split; [exact NS |]; split; [exact Others |].
split.
- intro Ho; destruct (list_eq_dec eq_dline_dec c0 o) as [E | Ne]; [exact E | exfalso].
  apply (o_not_sole P L C A o CS), (Others o Ho); intro E; apply Ne; symmetry; exact E.
- destruct (euler_tight P L C A o CT CS VX CN EU) as [_ Sph].
  apply (map_cases _ _ _ (component_ok P L C A o CT CS VX r) (Sph r Hr) (Cr_two_sided r) c0 Hc0).
Qed.

End Stage3.
