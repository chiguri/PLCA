(** * 頂点条件

    各 Point p について、p から出る Line（向きつき）を次の手順でたどる。
    1. p から出る Line (p,q0) をどれか 1 つ取る。
    2. 逆向き (q0,p) を含む Circuit で、その直後に続く Line (p,q1) に移る。
    3. これを繰り返す。
    頂点条件は「この繰り返しで p から出る Line がすべて現れる」こと。
    Area が周 Circuit の左側にあるという埋め込みの約束のもとでは、p のまわりを時計回りにたどることにあたる。

    この条件がないと、2 つの正方形が 2 点だけを共有する式（tests/TwoSquares.v）のように、
    constraints・consistency・connected・euler を満たすのに平面に描けない式ができる。 *)

From Stdlib Require Import List Relations Lia.
From PLCA Require Import PLCAobject.
Import ListNotations.

(** 閉じた列 c の中で、x の直後に y が来る（末尾の次は先頭） *)
Definition cyc_next (c : Circuit) (x y : Line) : Prop :=
  (exists l1 l2, c = l1 ++ x :: y :: l2) \/ (exists l, c = y :: l ++ [x]).

(** p から出る Line d の次の Line d'：reverse d を含む Circuit で reverse d の直後に来る Line *)
Definition next_around (C : list Circuit) (d d' : Line) : Prop :=
  exists c, In c C /\ cyc_next c (reverse d) d'.

(** d は Point p から出る Line（L にはどちらかの向きで入っている） *)
Definition out_dart (L : list Line) (p : Point) (d : Line) : Prop :=
  fst d = p /\ LIn d L.

(** 頂点条件：p から出る任意の Line から、next_around を繰り返して p から出る任意の Line に届く *)
Definition PLCAvertex (P : list Point) (L : list Line) (C : list Circuit) : Prop :=
  forall p d d', In p P -> out_dart L p d -> out_dart L p d' ->
    clos_refl_trans Line (next_around C) d d'.

(** ** 基本補題 *)

(** 先頭を末尾へ回しても、直後の関係は変わらない *)
Lemma cyc_next_rot1 (a : Line) (l : list Line) (x y : Line) :
  cyc_next (a :: l) x y -> cyc_next (l ++ [a]) x y.
Proof.
intros [[l1 [l2 E]] | [l0 E]].
- destruct l1 as [| b l1]; simpl in E; injection E as E1 E2.
  + subst a l; right; exists l2; reflexivity.
  + subst b l; left; exists l1, (l2 ++ [a]); now rewrite <- app_assoc.
- injection E as E1 E2; subst a l.
  left; exists l0, []; now rewrite <- app_assoc.
Qed.

From PLCA Require Import Rotate.

Lemma cyc_next_Rot (c c' : Circuit) (x y : Line) :
  Rot c c' -> cyc_next c x y -> cyc_next c' x y.
Proof.
induction 1 as [l | l l' a R IH]; intro H; [exact H |].
apply cyc_next_rot1, IH, H.
Qed.

(** 列の途中で x の直後に y が来る（巡回しない） *)
Definition adj (l : list Line) (x y : Line) : Prop := exists a b, l = a ++ x :: y :: b.

Lemma adj_app_l (l1 l2 : list Line) (x y : Line) : adj l1 x y -> adj (l1 ++ l2) x y.
Proof. intros [a [b ->]]; exists a, (b ++ l2); now rewrite <- app_assoc. Qed.

Lemma adj_app_r (l1 l2 : list Line) (x y : Line) : adj l2 x y -> adj (l1 ++ l2) x y.
Proof. intros [a [b ->]]; exists (l1 ++ a), b; now rewrite <- app_assoc. Qed.

Lemma adj_junction (a b : list Line) (x y : Line) : adj ((a ++ [x]) ++ y :: b) x y.
Proof. exists a, b; now rewrite <- app_assoc. Qed.

Lemma cyc_next_adj (c : Circuit) (x y : Line) : adj c x y -> cyc_next c x y.
Proof. intro H; now left. Qed.

Lemma cyc_next_wrap (b a : list Line) (x y : Line) : cyc_next ((y :: b) ++ a ++ [x]) x y.
Proof. right; exists (b ++ a); simpl; now rewrite <- app_assoc. Qed.

(** 2 つの列をつないだ閉じた列での「直後」の場合分け *)
Lemma cyc_next_app_inv (l1 l2 : list Line) (x y : Line) :
  cyc_next (l1 ++ l2) x y ->
  adj l1 x y \/ adj l2 x y \/
  (exists a b, l1 = a ++ [x] /\ l2 = y :: b) \/
  (exists a b, l2 = a ++ [x] /\ l1 = y :: b) \/
  (l1 = [] /\ cyc_next l2 x y) \/ (l2 = [] /\ cyc_next l1 x y).
Proof.
intros [[A [B E]] | [M E]].
- apply app_eq_app in E; destruct E as [l' [[E1 E2] | [E1 E2]]].
  + destruct l' as [| x' [| y' l'']].
    * simpl in E2; rewrite <- E2; right; left; exists [], B; reflexivity.
    * simpl in E2; injection E2 as <- <-; right; right; left; exists A, B; split; [exact E1 | reflexivity].
    * simpl in E2; injection E2 as <- <- _; left; exists A, l''; exact E1.
  + right; left; exists l', B; exact E2.
- destruct l1 as [| y1 l1].
  + right; right; right; right; left; split; [reflexivity | right; exists M; exact E].
  + simpl in E; injection E as -> E.
    destruct l2 as [| z l2] using rev_ind.
    * right; right; right; right; right; split; [reflexivity |].
      right; exists M; rewrite app_nil_r in E; now rewrite E.
    * rewrite app_assoc in E; apply app_inj_tail in E; destruct E as [_ ->].
      right; right; right; left; exists l2, l1; split; reflexivity.
Qed.

Lemma cyc_next_in (c : Circuit) (x y : Line) : cyc_next c x y -> In x c /\ In y c.
Proof.
intros [[a [b ->]] | [l ->]]; split.
- apply in_or_app; right; left; reflexivity.
- apply in_or_app; right; right; left; reflexivity.
- right; apply in_or_app; right; left; reflexivity.
- left; reflexivity.
Qed.

(** reverse_linelist の性質 *)
Lemma reverse_linelist_adj (F : list Line) (x y : Line) :
  adj F x y -> adj (reverse_linelist F) (reverse y) (reverse x).
Proof.
intros [a [b ->]]; rewrite reverse_linelist_app, !reverse_linelist_cons.
exists (reverse_linelist b), (reverse_linelist a).
rewrite <- !app_assoc; reflexivity.
Qed.

Lemma reverse_linelist_snoc (F : list Line) (x : Line) :
  reverse_linelist (F ++ [x]) = reverse x :: reverse_linelist F.
Proof. rewrite reverse_linelist_app; reflexivity. Qed.

Lemma reverse_reverse' (l : Line) : reverse (reverse l) = l.
Proof. destruct l; reflexivity. Qed.

(** 反射推移閉包の単調性 *)
Lemma crt_mono {X : Type} (R R' : relation X) :
  (forall x y, R x y -> clos_refl_trans X R' x y) ->
  forall x y, clos_refl_trans X R x y -> clos_refl_trans X R' x y.
Proof.
intros H x y; induction 1; [now apply H | apply rt_refl | eapply rt_trans; eauto].
Qed.

(** ** 耳の追加：Circuit を 2 つに分けても、古い 1 歩は新しい数歩で置き換えられる

    古い Circuit c は（回転を除いて）u ++ w。u は y から z へ、w は z から y へ向かう。
    新しく y から z への道 F（新しい Line の列）を足すと、c は
      c1 = u ++ reverse_linelist F   と   c2 = F ++ w
    の 2 つに分かれる（いずれも回転を除いて）。
    add_inline は F = [(y,z)]、add_inpath は F = (y,s) :: al ++ [(e,z)]。 *)

Definition in_upto_rot (C : list Circuit) (c : Circuit) : Prop :=
  exists c', In c' C /\ Rot c c'.

Lemma next_around_of_rot (C : list Circuit) (c : Circuit) (d d' : Line) :
  in_upto_rot C c -> cyc_next c (reverse d) d' -> next_around C d d'.
Proof.
intros [c' [Hin R]] H; exists c'; split; [exact Hin | exact (cyc_next_Rot c c' _ _ R H)].
Qed.

Section Ear.

Variables (C C' : list Circuit) (c : Circuit) (u w F : list Line).

Hypothesis Hc : Rot c (u ++ w).
Hypothesis Hc1 : in_upto_rot C' (u ++ reverse_linelist F).
Hypothesis Hc2 : in_upto_rot C' (F ++ w).
Hypothesis Hothers : forall c0, In c0 C -> c0 <> c -> In c0 C'.
Hypothesis Hw : w <> [].
Hypothesis HF : F <> [].
Hypothesis HuF : u = [] -> 2 <= length F.

Lemma ear_step (d d' : Line) :
  next_around C d d' -> clos_refl_trans Line (next_around C') d d'.
Proof.
intros [c0 [Hin Hn]].
destruct (list_eq_dec eq_dline_dec c0 c) as [-> | Hne];
  [| apply rt_step; exists c0; split; [now apply Hothers | exact Hn]].
apply (cyc_next_Rot _ _ _ _ Hc) in Hn.
destruct F as [| f0 F'] eqn:EF; [contradiction |].
assert (Hlast : exists F'' fl, f0 :: F' = F'' ++ [fl]).
{ destruct (@exists_last _ (f0 :: F') ltac:(discriminate)) as [F'' [fl E]]; now exists F'', fl. }
destruct Hlast as [F'' [fl EL]].
assert (RF : reverse_linelist (f0 :: F') = reverse fl :: reverse_linelist F'').
{ rewrite EL, reverse_linelist_snoc; reflexivity. }
assert (RF' : exists R, reverse_linelist (f0 :: F') = R ++ [reverse f0]).
{ exists (reverse_linelist F'); apply reverse_linelist_cons. }
destruct RF' as [R ER].
set (x := reverse d) in *.
apply cyc_next_app_inv in Hn.
destruct Hn as [Ha | [Ha | [[a [b [Eu Ew]]] | [[a [b [Ew Eu]]] | [[Eu Hw'] | [Ew _]]]]]].
- (* u の中 *)
  apply rt_step; apply (next_around_of_rot _ _ _ _ Hc1); now apply cyc_next_adj, adj_app_l.
- (* w の中 *)
  apply rt_step; apply (next_around_of_rot _ _ _ _ Hc2); now apply cyc_next_adj, adj_app_r.
- (* u の末尾 → w の先頭：u の末尾 → reverse fl → w の先頭 *)
  apply rt_trans with (reverse fl).
  + apply rt_step; apply (next_around_of_rot _ _ _ _ Hc1).
    rewrite Eu, RF; apply cyc_next_adj, adj_junction.
  + apply rt_step; apply (next_around_of_rot _ _ _ _ Hc2).
    rewrite reverse_reverse', EL, Ew; apply cyc_next_adj, adj_junction.
- (* w の末尾 → u の先頭：w の末尾 → f0 → u の先頭 *)
  apply rt_trans with f0.
  + apply rt_step; apply (next_around_of_rot _ _ _ _ Hc2).
    rewrite Ew; apply cyc_next_wrap.
  + apply rt_step; apply (next_around_of_rot _ _ _ _ Hc1).
    rewrite Eu, ER; apply cyc_next_wrap.
- (* u が空：c = w *)
  subst u; simpl in Hc1.
  destruct Hw' as [Ha | [m Em]].
  + apply rt_step; apply (next_around_of_rot _ _ _ _ Hc2); now apply cyc_next_adj, adj_app_r.
  + (* w の末尾 → w の先頭：w の末尾 → f0 → reverse fl → w の先頭 *)
    assert (L2 : 2 <= length (f0 :: F')) by (apply HuF; reflexivity).
    destruct F' as [| f1 F1]; [simpl in L2; inversion L2; inversion H0 |].
    apply rt_trans with f0; [| apply rt_trans with (reverse fl)].
    * apply rt_step; apply (next_around_of_rot _ _ _ _ Hc2).
      rewrite Em; right; exists ((f1 :: F1) ++ d' :: m); simpl; now rewrite <- !app_assoc.
    * apply rt_step; apply (next_around_of_rot _ _ _ _ Hc1).
      (* reverse_linelist (f0 :: f1 :: F1) = reverse fl :: ... ++ [reverse f0] *)
      assert (EL1 : exists M, f1 :: F1 = M ++ [fl]).
      { destruct F'' as [| g F'']; simpl in EL; injection EL as E1 E2;
          [discriminate | exists F''; exact E2]. }
      destruct EL1 as [M EM].
      rewrite reverse_linelist_cons, EM, reverse_linelist_snoc.
      right; exists (reverse_linelist M); reflexivity.
    * apply rt_step; apply (next_around_of_rot _ _ _ _ Hc2).
      rewrite reverse_reverse', EL, Em; apply cyc_next_adj, adj_junction.
- contradiction.
Qed.

(** 古い relation で届くなら新しい relation でも届く *)
Lemma ear_reach (d d' : Line) :
  clos_refl_trans Line (next_around C) d d' -> clos_refl_trans Line (next_around C') d d'.
Proof. apply crt_mono, ear_step. Qed.

End Ear.

(** ** 点の列が作る道 *)

Fixpoint lines_of (ps : list Point) : list Line :=
  match ps with
  | p :: ((q :: _) as r) => (p, q) :: lines_of r
  | _ => []
  end.

Lemma lines_of_cons2 (p q : Point) (r : list Point) : lines_of (p :: q :: r) = (p, q) :: lines_of (q :: r).
Proof. reflexivity. Qed.

Lemma lines_of_app_cons (A B : list Point) (q : Point) :
  lines_of (A ++ q :: B) = lines_of (A ++ [q]) ++ lines_of (q :: B).
Proof.
induction A as [| a A IH]; [reflexivity |].
destruct A as [| a' A]; simpl; [reflexivity |].
simpl in IH; rewrite IH; reflexivity.
Qed.

Lemma lines_of_snoc (A : list Point) (a q : Point) :
  lines_of (A ++ [a; q]) = lines_of (A ++ [a]) ++ [(a, q)].
Proof.
change (A ++ [a; q]) with (A ++ a :: [q]); rewrite lines_of_app_cons; reflexivity.
Qed.

Lemma lines_of_in (ps : list Point) (a b : Point) : In (a, b) (lines_of ps) -> In a ps /\ In b ps.
Proof.
induction ps as [| p ps IH]; [contradiction |].
destruct ps as [| q ps]; [contradiction |].
rewrite lines_of_cons2; intros [E | H].
- injection E as -> ->; split; [left | right; left]; reflexivity.
- destruct (IH H); split; right; assumption.
Qed.

Lemma eq_ul_iff (l1 l2 : Line) : eq_ul l1 l2 <-> l2 = l1 \/ l2 = reverse l1.
Proof.
split.
- intros [l | x y E]; [left | right]; congruence.
- intros [-> | ->]; [apply ul_refl | now apply reverse_ul].
Qed.

Lemma LIn_cases (d : Line) (l : list Line) : LIn d l -> In d l \/ In (reverse d) l.
Proof.
unfold LIn; induction l as [| x l IH]; simpl; [contradiction |].
intros [E | H].
- apply eq_ul_iff in E; destruct E as [-> | ->]; [left; left; reflexivity | right; left; reflexivity].
- destruct (IH H); [left; right | right; right]; assumption.
Qed.

Lemma In_LIn (d : Line) (l : list Line) : In d l -> LIn d l.
Proof. intro H; apply in_lin; exact H. Qed.

Lemma In_LIn_rev (d : Line) (l : list Line) : In (reverse d) l -> LIn d l.
Proof.
unfold LIn; induction l as [| x l IH]; simpl; [contradiction |].
intros [E | H]; [left; apply reverse_ul; symmetry; exact E | right; auto].
Qed.

(** 道の途中の点 q：q のまわりの Line は前後の 2 本だけ *)
Section Interior.

Variables (A B : list Point) (a q b : Point).
Hypothesis HnA : ~ In q (A ++ [a]).
Hypothesis HnB : ~ In q (b :: B).

Lemma interior_split :
  lines_of ((A ++ [a]) ++ q :: b :: B) = (lines_of (A ++ [a]) ++ [(a, q)]) ++ (q, b) :: lines_of (b :: B).
Proof.
rewrite lines_of_app_cons. rewrite <- (app_assoc A [a] [q]). simpl (app [a] [q]).
rewrite lines_of_snoc, lines_of_cons2; reflexivity.
Qed.

Lemma interior_adj : adj (lines_of ((A ++ [a]) ++ q :: b :: B)) (a, q) (q, b).
Proof.
rewrite interior_split.
exists (lines_of (A ++ [a])), (lines_of (b :: B)). now rewrite <- app_assoc.
Qed.

Lemma interior_darts (d : Line) :
  LIn d (lines_of ((A ++ [a]) ++ q :: b :: B)) -> fst d = q -> d = (q, b) \/ d = (q, a).
Proof.
rewrite interior_split.
intros H Hq; apply LIn_cases in H; destruct d as [d1 d2]; simpl in Hq; subst d1.
unfold reverse in H; cbn [fst snd] in H.
assert (NA : forall x, In x (lines_of (A ++ [a])) -> fst x <> q /\ snd x <> q).
{ intros [x1 x2] Hx; apply lines_of_in in Hx; cbn [fst snd]; split; intro E; subst; apply HnA; tauto. }
assert (NB : forall x, In x (lines_of (b :: B)) -> fst x <> q /\ snd x <> q).
{ intros [x1 x2] Hx; apply lines_of_in in Hx; cbn [fst snd]; split; intro E; subst; apply HnB; tauto. }
assert (Haq : a <> q) by (intro E; apply HnA; rewrite E; apply in_or_app; right; left; reflexivity).
assert (Hbq : b <> q) by (intro E; apply HnB; rewrite E; left; reflexivity).
destruct H as [H | H]; apply in_app_or in H; destruct H as [H | H];
  try (apply in_app_or in H; destruct H as [H | H]).
- destruct (NA _ H) as [N _]; cbn in N; congruence.
- destruct H as [E | []]; inversion E; congruence.
- destruct H as [E | H]; [inversion E; left; reflexivity |].
  destruct (NB _ H) as [N _]; cbn in N; congruence.
- destruct (NA _ H) as [_ N]; cbn in N; congruence.
- destruct H as [E | []]; inversion E; right; reflexivity.
- destruct H as [E | H]; [inversion E; congruence |].
  destruct (NB _ H) as [_ N]; cbn in N; congruence.
Qed.

End Interior.

(** 道 y :: ns ++ [z] の最初と最後の Line *)
Definition path_first (y : Point) (ns : list Point) (z : Point) : Line :=
  (y, match ns with [] => z | n :: _ => n end).
Definition path_last (y : Point) (ns : list Point) (z : Point) : Line :=
  (last (y :: ns) y, z).

Lemma last_default (a : Point) (l : list Point) (d1 d2 : Point) : last (a :: l) d1 = last (a :: l) d2.
Proof. revert a; induction l as [| b l IH]; intro a; [reflexivity |]. apply (IH b). Qed.

Lemma lines_of_snoc' (ns : list Point) (y z : Point) :
  lines_of (y :: ns ++ [z]) = lines_of (y :: ns) ++ [(last (y :: ns) y, z)].
Proof.
revert y; induction ns as [| n ns IH]; intro y; [reflexivity |].
change (y :: (n :: ns) ++ [z]) with (y :: n :: (ns ++ [z])).
rewrite lines_of_cons2. rewrite IH.
change (last (y :: n :: ns) y) with (last (n :: ns) y).
rewrite (last_default n ns y n); reflexivity.
Qed.

Lemma path_first_eq (y : Point) (ns : list Point) (z : Point) :
  exists F', lines_of (y :: ns ++ [z]) = path_first y ns z :: F'.
Proof. destruct ns as [| n ns]; [exists []; reflexivity | exists (lines_of (n :: ns ++ [z])); reflexivity]. Qed.

Lemma path_last_eq (y : Point) (ns : list Point) (z : Point) :
  exists F'', lines_of (y :: ns ++ [z]) = F'' ++ [path_last y ns z].
Proof. exists (lines_of (y :: ns)); apply lines_of_snoc'. Qed.

Lemma path_length (y : Point) (ns : list Point) (z : Point) :
  length (lines_of (y :: ns ++ [z])) = S (length ns).
Proof.
revert y; induction ns as [| n ns IH]; intro y; [reflexivity |].
change (y :: (n :: ns) ++ [z]) with (y :: n :: (ns ++ [z])).
rewrite lines_of_cons2. change (length ((y, n) :: lines_of (n :: ns ++ [z]))) with (S (length (lines_of (n :: ns ++ [z])))).
rewrite IH; reflexivity.
Qed.

Lemma last_in (y : Point) (ns : list Point) : ns <> [] -> In (last (y :: ns) y) ns.
Proof.
revert y; induction ns as [| n ns IH]; intros y H; [contradiction |].
destruct ns as [| n' ns]; [left; reflexivity |].
right; change (last (y :: n :: n' :: ns) y) with (last (n :: n' :: ns) y).
rewrite (last_default n (n' :: ns) y n). apply (IH n); discriminate.
Qed.

(** 道の Line で、始点が古い Point であるものは、最初の Line か、最後の Line の逆向き *)
Lemma path_old_darts (P : list Point) (y : Point) (ns : list Point) (z : Point) (d : Line) :
  (forall q, In q ns -> ~ In q P) ->
  LIn d (lines_of (y :: ns ++ [z])) -> In (fst d) P ->
  d = path_first y ns z \/ d = reverse (path_last y ns z).
Proof.
intros Hf H Hd.
destruct ns as [| n ns].
- apply LIn_cases in H; destruct H as [[E | []] | [E | []]]; [left; now rewrite <- E |].
  right; unfold path_last; cbn; rewrite E; symmetry; apply reverse_reverse'.
- change (y :: (n :: ns) ++ [z]) with (y :: n :: (ns ++ [z])) in H.
  rewrite lines_of_cons2 in H.
  change (n :: ns ++ [z]) with (n :: ns ++ [z]) in H.
  rewrite lines_of_snoc' in H.
  assert (Hn : forall a b, In (a, b) (lines_of (n :: ns)) -> ~ In a P /\ ~ In b P).
  { intros a b Hab; apply lines_of_in in Hab; split; apply Hf; tauto. }
  assert (Hl : In (last (n :: ns) n) (n :: ns)).
  { destruct ns as [| n' ns]; [left; reflexivity |]. right; apply (last_in n); discriminate. }
  apply LIn_cases in H; destruct d as [d1 d2]; unfold reverse in H; cbn [fst snd] in H, Hd.
  destruct H as [[E | H] | [E | H]].
  + left; unfold path_first; now rewrite <- E.
  + apply in_app_or in H; destruct H as [H | [E | []]].
    * destruct (Hn _ _ H) as [N _]; contradiction.
    * injection E as E1 E2; exfalso; apply (Hf (last (n :: ns) n)); [exact Hl | rewrite <- E1 in Hd; exact Hd].
  + injection E as E1 E2; exfalso; apply (Hf n); [left; reflexivity | rewrite E2; exact Hd].
  + apply in_app_or in H; destruct H as [H | [E | []]].
    * destruct (Hn _ _ H) as [_ N]; contradiction.
    * injection E as E1 E2; right; unfold path_last, reverse; cbn [fst snd]; rewrite <- E1, <- E2.
      change (last (y :: n :: ns) y) with (last (n :: ns) y); now rewrite (last_default n ns y n).
Qed.

(** ** 耳を足しても頂点条件は保たれる *)

Section EarVertex.

Variables (P P' : list Point) (L L' : list Line) (C C' : list Circuit).
Variables (c : Circuit) (u w : list Line) (y z : Point) (ns : list Point).

Local Notation F := (lines_of (y :: ns ++ [z])).
Local Notation f0 := (path_first y ns z).
Local Notation fl := (path_last y ns z).

Hypothesis Hold : PLCAvertex P L C.
Hypothesis HLP : forall p l, LIn l L -> InPL p l -> In p P.
Hypothesis Hy : In y P.
Hypothesis Hz : In z P.
Hypothesis Hfresh : forall q, In q ns -> ~ In q P.
Hypothesis Hnd : NoDup ns.
Hypothesis HP' : forall p, In p P' -> In p P \/ In p ns.
Hypothesis HL' : forall d, LIn d L' -> LIn d L \/ LIn d F.
Hypothesis Hc : Rot c (u ++ w).
Hypothesis Hc1 : in_upto_rot C' (u ++ reverse_linelist F).
Hypothesis Hc2 : in_upto_rot C' (F ++ w).
Hypothesis Hothers : forall c0, In c0 C -> c0 <> c -> In c0 C'.
Hypothesis Hw_first : exists wh W, w = wh :: W /\ fst wh = z /\ LIn wh L.
Hypothesis Hw_last : exists W wl, w = W ++ [wl] /\ snd wl = y /\ LIn wl L.
Hypothesis Hu_first : u = [] \/ exists uh U, u = uh :: U /\ fst uh = y /\ LIn uh L.
Hypothesis Hu_last : u = [] \/ exists U ul, u = U ++ [ul] /\ snd ul = z /\ LIn ul L.
Hypothesis Hu_nil : u = [] -> y = z /\ ns <> [].

Local Notation reach' := (clos_refl_trans Line (next_around C')).

Lemma LIn_rev (l : Line) (K : list Line) : LIn l K -> LIn (reverse l) K.
Proof.
intro H; apply LIn_cases in H; destruct H as [H | H].
- apply In_LIn_rev; now rewrite reverse_reverse'.
- now apply In_LIn.
Qed.

Lemma next_around_rev (d d' : Line) (c0 : Circuit) :
  in_upto_rot C' c0 -> cyc_next c0 d d' -> next_around C' (reverse d) d'.
Proof. intros H1 H2; apply (next_around_of_rot _ c0); [exact H1 | now rewrite reverse_reverse']. Qed.

Lemma F_nonempty : F <> [].
Proof. destruct (path_first_eq y ns z) as [F1 E]; rewrite E; discriminate. Qed.

Lemma old_reach (p : Point) (o1 o2 : Line) :
  In p P -> out_dart L p o1 -> out_dart L p o2 -> reach' o1 o2.
Proof.
intros Hp H1 H2.
destruct Hw_first as [wh [W [Ew _]]].
apply (ear_reach C C' c u w F Hc Hc1 Hc2 Hothers ltac:(rewrite Ew; discriminate) F_nonempty).
- intro Hu; rewrite path_length; destruct (Hu_nil Hu) as [_ Hn]; destruct ns; [contradiction | simpl; lia].
- exact (Hold p o1 o2 Hp H1 H2).
Qed.

(** reverse F の先頭と末尾 *)
Lemma revF_first : exists R, reverse_linelist F = reverse fl :: R.
Proof.
destruct (path_last_eq y ns z) as [F2 E]; rewrite E, reverse_linelist_snoc; eexists; reflexivity.
Qed.

Lemma revF_last : exists R, reverse_linelist F = R ++ [reverse f0].
Proof.
destruct (path_first_eq y ns z) as [F1 E]; rewrite E, reverse_linelist_cons; eexists; reflexivity.
Qed.

(** 各ステップ *)
Lemma S1 (W : list Line) (wl : Line) : w = W ++ [wl] -> next_around C' (reverse wl) f0.
Proof.
intro Ew; apply (next_around_rev _ _ _ Hc2).
destruct (path_first_eq y ns z) as [F1 E]; rewrite E, Ew; apply cyc_next_wrap.
Qed.

Lemma S2 (uh : Line) (U : list Line) : u = uh :: U -> next_around C' f0 uh.
Proof.
intro Eu; apply (next_around_of_rot _ _ _ _ Hc1).
destruct revF_last as [R ER]; rewrite Eu, ER; apply cyc_next_wrap.
Qed.

Lemma S3 (U : list Line) (ul : Line) : u = U ++ [ul] -> next_around C' (reverse ul) (reverse fl).
Proof.
intro Eu; apply (next_around_rev _ _ _ Hc1).
destruct revF_first as [R ER]; rewrite Eu, ER; apply cyc_next_adj, adj_junction.
Qed.

Lemma S4 (wh : Line) (W : list Line) : w = wh :: W -> next_around C' (reverse fl) wh.
Proof.
intro Ew; apply (next_around_rev _ _ _ Hc2).
destruct (path_last_eq y ns z) as [F2 E]; rewrite E, Ew; apply cyc_next_adj, adj_junction.
Qed.

Lemma S5 : u = [] -> next_around C' f0 (reverse fl).
Proof.
intro Eu; apply (next_around_of_rot _ _ _ _ Hc1); rewrite Eu, app_nil_l.
destruct (Hu_nil Eu) as [_ Hn].
assert (Ens : exists n ns', ns = n :: ns') by (destruct ns; [contradiction | eauto]).
destruct Ens as [n [ns' Ens]]; rewrite Ens.
change (lines_of (y :: (n :: ns') ++ [z])) with ((y, n) :: lines_of (n :: ns' ++ [z])).
destruct (path_last_eq n ns' z) as [M EM].
assert (Efl : path_last n ns' z = path_last y (n :: ns') z).
{ unfold path_last; change (last (y :: n :: ns') y) with (last (n :: ns') y).
  now rewrite (last_default n ns' y n). }
rewrite EM, Efl, reverse_linelist_cons, reverse_linelist_snoc.
right; exists (reverse_linelist M); reflexivity.
Qed.

Lemma fst_f0 : fst f0 = y.
Proof. reflexivity. Qed.

Lemma fst_rfl : fst (reverse fl) = z.
Proof. reflexivity. Qed.

Theorem ear_vertex : PLCAvertex P' L' C'.
Proof.
intros p d d' Hp [Hdp HdL] [Hdp' HdL'].
destruct (HP' p Hp) as [HpP | Hpn].
- (* 古い Point *)
  assert (Out : forall e, fst e = p -> LIn e L' -> exists o, out_dart L p o /\ reach' e o).
  { intros e He HeL; destruct (HL' e HeL) as [Ho | Hn].
    - exists e; split; [split; assumption | apply rt_refl].
    - destruct (path_old_darts P y ns z e Hfresh Hn ltac:(rewrite He; exact HpP)) as [-> | ->].
      + (* f0：y にある *)
        destruct Hu_first as [Eu | [uh [U [Eu [Fu Lu]]]]].
        * destruct Hw_first as [wh [W [Ew [Fw Lw]]]].
          exists wh; split; [split; [rewrite Fw, <- He; destruct (Hu_nil Eu) as [-> _]; reflexivity | exact Lw] |].
          eapply rt_trans; apply rt_step; [apply S5, Eu | apply (S4 wh W Ew)].
        * exists uh; split; [split; [rewrite Fu, <- He; reflexivity | exact Lu] | apply rt_step, (S2 uh U Eu)].
      + (* reverse fl：z にある *)
        destruct Hw_first as [wh [W [Ew [Fw Lw]]]].
        exists wh; split; [split; [rewrite Fw, <- He; reflexivity | exact Lw] | apply rt_step, (S4 wh W Ew)]. }
  assert (In' : forall e, fst e = p -> LIn e L' -> exists o, out_dart L p o /\ reach' o e).
  { intros e He HeL; destruct (HL' e HeL) as [Ho | Hn].
    - exists e; split; [split; assumption | apply rt_refl].
    - destruct (path_old_darts P y ns z e Hfresh Hn ltac:(rewrite He; exact HpP)) as [-> | ->].
      + destruct Hw_last as [W [wl [Ew [Sw Lw]]]].
        exists (reverse wl); split; [split; [unfold reverse; simpl; rewrite Sw, <- He; reflexivity | now apply LIn_rev] |].
        apply rt_step, (S1 W wl Ew).
      + destruct Hu_last as [Eu | [U [ul [Eu [Su Lu]]]]].
        * destruct Hw_last as [W [wl [Ew [Sw Lw]]]].
          exists (reverse wl); split.
          { split; [unfold reverse; simpl; rewrite Sw, <- He; destruct (Hu_nil Eu) as [-> _]; reflexivity | now apply LIn_rev]. }
          eapply rt_trans; apply rt_step; [apply (S1 W wl Ew) | apply S5, Eu].
        * exists (reverse ul); split; [split; [unfold reverse; simpl; rewrite Su, <- He; reflexivity | now apply LIn_rev] |].
          apply rt_step, (S3 U ul Eu). }
  destruct (Out d Hdp HdL) as [o1 [Ho1 R1]], (In' d' Hdp' HdL') as [o2 [Ho2 R2]].
  eapply rt_trans; [exact R1 | eapply rt_trans; [exact (old_reach p o1 o2 HpP Ho1 Ho2) | exact R2]].
- (* 新しい Point：道の途中 *)
  destruct (in_split p ns Hpn) as [N1 [N2 En]].
  destruct (@exists_last _ (y :: N1) ltac:(discriminate)) as [A [a EA]].
  destruct (N2 ++ [z]) as [| b B] eqn:EB; [destruct N2; discriminate |].
  assert (Eps : y :: ns ++ [z] = (A ++ [a]) ++ p :: b :: B).
  { rewrite <- EA, En, <- EB; simpl; now rewrite <- app_assoc. }
  assert (HpnP : ~ In p P) by (apply Hfresh, Hpn).
  assert (HnA : ~ In p (A ++ [a])).
  { rewrite <- EA; intros [E | H]; [apply HpnP; rewrite <- E; exact Hy |].
    rewrite En in Hnd; apply NoDup_remove_2 in Hnd; apply Hnd, in_or_app; now left. }
  assert (HnB : ~ In p (b :: B)).
  { rewrite <- EB; intro H; apply in_app_or in H; destruct H as [H | [E | []]].
    - rewrite En in Hnd; apply NoDup_remove_2 in Hnd; apply Hnd, in_or_app; now right.
    - apply HpnP; rewrite <- E; exact Hz. }
  assert (Dart : forall e, fst e = p -> LIn e L' -> e = (p, b) \/ e = (p, a)).
  { intros e He HeL; destruct (HL' e HeL) as [Ho | Hn].
    - exfalso; apply HpnP, (HLP p e Ho); unfold InPL; now left.
    - rewrite Eps in Hn; exact (interior_darts A B a p b HnA HnB e Hn He). }
  assert (Adj := interior_adj A B a p b). rewrite <- Eps in Adj.
  assert (Sba : next_around C' (p, b) (p, a)).
  { apply (next_around_of_rot _ _ _ _ Hc1); apply cyc_next_adj, adj_app_r.
    exact (reverse_linelist_adj _ _ _ Adj). }
  assert (Sab : next_around C' (p, a) (p, b)).
  { apply (next_around_of_rot _ _ _ _ Hc2); apply cyc_next_adj, adj_app_l; exact Adj. }
  destruct (Dart d Hdp HdL) as [-> | ->], (Dart d' Hdp' HdL') as [-> | ->];
    first [apply rt_refl | apply rt_step; assumption].
Qed.

End EarVertex.

(** ** 輪：x から x へ戻る道 x :: ns ++ [x] *)

Section CycleVertex.

Variables (C' : list Circuit) (x : Point) (ns : list Point).

Local Notation F := (lines_of (x :: ns ++ [x])).
Local Notation reach' := (clos_refl_trans Line (next_around C')).

Hypothesis Hnd : NoDup ns.
Hypothesis Hx : ~ In x ns.
Hypothesis Hne : ns <> [].
Hypothesis HcF : in_upto_rot C' F.
Hypothesis HcR : in_upto_rot C' (reverse_linelist F).

Theorem cycle_local (p : Point) (d d' : Line) :
  In p (x :: ns) -> fst d = p -> LIn d F -> fst d' = p -> LIn d' F -> reach' d d'.
Proof.
intros Hp Hd HdF Hd' HdF'.
destruct Hp as [<- | Hpn].
- (* 基点 x：x から出るのは最初の Line と、最後の Line の逆向きだけ *)
  assert (Hfresh : forall q, In q ns -> ~ In q [x]) by (intros q Hq [E | []]; subst; contradiction).
  assert (Cls : forall e, fst e = x -> LIn e F -> e = path_first x ns x \/ e = reverse (path_last x ns x)).
  { intros e He HeF; apply (path_old_darts [x] x ns x e Hfresh HeF); rewrite He; left; reflexivity. }
  assert (S_a : next_around C' (path_first x ns x) (reverse (path_last x ns x))).
  { apply (next_around_of_rot _ _ _ _ HcR).
    destruct ns as [| n ns'] eqn:Ens; [contradiction |].
    change (lines_of (x :: (n :: ns') ++ [x])) with ((x, n) :: lines_of (n :: ns' ++ [x])).
    destruct (path_last_eq n ns' x) as [M EM].
    assert (Efl : path_last n ns' x = path_last x (n :: ns') x).
    { unfold path_last; change (last (x :: n :: ns') x) with (last (n :: ns') x).
      now rewrite (last_default n ns' x n). }
    rewrite EM, Efl, reverse_linelist_cons, reverse_linelist_snoc.
    right; exists (reverse_linelist M); reflexivity. }
  assert (S_b : next_around C' (reverse (path_last x ns x)) (path_first x ns x)).
  { apply (next_around_of_rot _ _ _ _ HcF); rewrite reverse_reverse'.
    destruct (path_first_eq x ns x) as [F1 E1].
    destruct (path_last_eq x ns x) as [F2 E2].
    (* F = f0 :: F1 = F2 ++ [fl]、長さ 2 以上なので f0 :: M ++ [fl] の形 *)
    destruct ns as [| n ns'] eqn:Ens; [contradiction |].
    change (lines_of (x :: (n :: ns') ++ [x])) with ((x, n) :: lines_of (n :: ns' ++ [x])) in *.
    destruct (path_last_eq n ns' x) as [M EM].
    assert (Efl : path_last n ns' x = path_last x (n :: ns') x).
    { unfold path_last; change (last (x :: n :: ns') x) with (last (n :: ns') x).
      now rewrite (last_default n ns' x n). }
    rewrite EM, Efl. right; exists M; reflexivity. }
  destruct (Cls d Hd HdF) as [-> | ->], (Cls d' Hd' HdF') as [-> | ->];
    first [apply rt_refl | apply rt_step; assumption].
- (* 途中の点 *)
  destruct (in_split p ns Hpn) as [N1 [N2 En]].
  destruct (@exists_last _ (x :: N1) ltac:(discriminate)) as [A [a EA]].
  destruct (N2 ++ [x]) as [| b B] eqn:EB; [destruct N2; discriminate |].
  assert (Eps : x :: ns ++ [x] = (A ++ [a]) ++ p :: b :: B).
  { rewrite <- EA, En, <- EB; simpl; now rewrite <- app_assoc. }
  assert (Hpx : p <> x) by (intro E; subst; contradiction).
  assert (HnA : ~ In p (A ++ [a])).
  { rewrite <- EA; intros [E | H]; [congruence |].
    rewrite En in Hnd; apply NoDup_remove_2 in Hnd; apply Hnd, in_or_app; now left. }
  assert (HnB : ~ In p (b :: B)).
  { rewrite <- EB; intro H; apply in_app_or in H; destruct H as [H | [E | []]]; [| congruence].
    rewrite En in Hnd; apply NoDup_remove_2 in Hnd; apply Hnd, in_or_app; now right. }
  assert (Dart : forall e, fst e = p -> LIn e F -> e = (p, b) \/ e = (p, a)).
  { intros e He HeF; rewrite Eps in HeF; exact (interior_darts A B a p b HnA HnB e HeF He). }
  assert (Adj := interior_adj A B a p b). rewrite <- Eps in Adj.
  assert (Sba : next_around C' (p, b) (p, a)).
  { apply (next_around_of_rot _ _ _ _ HcR); apply cyc_next_adj.
    exact (reverse_linelist_adj _ _ _ Adj). }
  assert (Sab : next_around C' (p, a) (p, b)).
  { apply (next_around_of_rot _ _ _ _ HcF); apply cyc_next_adj; exact Adj. }
  destruct (Dart d Hd HdF) as [-> | ->], (Dart d' Hd' HdF') as [-> | ->];
    first [apply rt_refl | apply rt_step; assumption].
Qed.

End CycleVertex.

(** ** simplepath は点の列が作る道 *)

From PLCA Require Import PLCApath.

Lemma simplepath_lines_of (a b : Point) (pl : list Point) (ll : list Line) :
  simplepath a b pl ll ->
  ll = lines_of pl /\ NoDup pl /\ (exists M, pl = a :: M) /\ (exists M, pl = M ++ [b]).
Proof.
induction 1 as [p | p1 p2 p3 pl ll H IH Hn].
- repeat split; [constructor; [intros [] | constructor] | exists []; reflexivity | exists []; reflexivity].
- destruct IH as [-> [Hnd [[M1 E1] [M2 E2]]]].
  repeat split.
  + rewrite E1; reflexivity.
  + constructor; assumption.
  + exists pl; reflexivity.
  + exists (p3 :: M2); rewrite E2; reflexivity.
Qed.
