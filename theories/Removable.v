(** * 外せる部分（B の段階 3 の仕上げ）

    球面で two_sided な地図と面 c0 について、
    - 耳の場合：両側 n1, n2 のうち少なくとも一方は c0 でない耳がある、または
    - 単純閉路の場合：面はちょうど 2 つ（g と、g を逆にたどったもの）で、g の出発点は互いに異なる。 *)

From Stdlib Require Import List Relations Lia Permutation Arith.
From PLCA Require Import EqIn Rotate PLCAobject PLCAvertex Graph MapEuler Split Ear Components EarDelete EarFace.
Import ListNotations.

Lemma NoDup_map_inj_in_gen {X Y : Type} (f : X -> Y) (K : list X) :
  NoDup K -> (forall a b, In a K -> In b K -> f a = f b -> a = b) -> NoDup (map f K).
Proof.
induction 1 as [| x K Hx Hnd IH]; intro Inj; simpl; constructor.
- intro H; apply in_map_iff in H; destruct H as [b [E Hb]].
  assert (b = x) by (apply Inj; [now right | now left | exact E]). subst; contradiction.
- apply IH; intros a b Ha Hb; apply Inj; now right.
Qed.

(** LIn d L で、L のどの Line も S に（向きを無視して）入っていれば、LIn d S *)
Lemma LIn_mono_any (d : Line) (L S : list Line) : LIn d L -> (forall l, In l L -> LIn l S) -> LIn d S.
Proof.
intros H Cov; apply LIn_cases in H; destruct H as [H | H]; [exact (Cov d H) |].
rewrite <- (reverse_reverse' d); apply LIn_reverse, Cov, H.
Qed.

Section Cases.

Variables (P : list Point) (L : list Line) (C : list Circuit).
Hypothesis M : MapOK P L C.
Hypothesis Sph : length P + length C = length L + 2.
Hypothesis TS : two_sided C.

(** 向きつき Line を L に入っている向きへ *)
Definition canon (d : Line) : Line := if in_dec eq_dline_dec d L then d else reverse d.

Lemma canon_ul (d : Line) : eq_ul (canon d) d.
Proof. unfold canon; destruct (in_dec eq_dline_dec d L); [constructor | constructor 2; apply reverse_reverse']. Qed.

Lemma canon_in (d : Line) : LIn d L -> In (canon d) L.
Proof. intro H; unfold canon; destruct (in_dec eq_dline_dec d L) as [Y | N]; [exact Y |]; destruct (LIn_cases _ _ H); [contradiction | assumption]. Qed.

(** 1 つの面が全部の Line を通るなら、その長さは |L| *)
Lemma face_len (g : Circuit) : In g C -> (forall l, In l L -> LIn l g) -> length g = length L.
Proof.
intros Hg Cov.
assert (ND : NoDup (map canon g)).
{ apply NoDup_map_inj_in_gen; [exact (mo_nodupc _ _ _ M g Hg) |].
  intros a b Ha Hb E. assert (U1 : eq_ul (canon a) b) by (rewrite E; apply canon_ul).
  assert (U := eq_ul_trans _ _ _ (eq_ul_sym _ _ (canon_ul a)) U1).
  apply eq_ul_cases in U; destruct U as [U | U]; [symmetry; exact U |].
  exfalso; apply (TS g a Hg Ha); rewrite <- U; exact Hb. }
assert (Inc1 : incl (map canon g) L) by (intros x Hx; apply in_map_iff in Hx; destruct Hx as [d [<- Hd]]; apply canon_in, (mo_CL _ _ _ M g d Hg Hd)).
assert (Inc2 : incl L (map canon g)).
{ intros l Hl; destruct (LIn_cases _ _ (Cov l Hl)) as [X | X].
  - apply in_map_iff; exists l; split; [unfold canon; destruct (in_dec eq_dline_dec l L); [reflexivity | contradiction] | exact X].
  - apply in_map_iff; exists (reverse l); split; [| exact X]. unfold canon; destruct (in_dec eq_dline_dec (reverse l) L) as [Y | _].
    + apply (mo_ulL _ _ _ M _ _ Y Hl); constructor 2; apply reverse_reverse'.
    + apply reverse_reverse'. }
assert (A1 := NoDup_incl_length ND Inc1); assert (A2 := NoDup_incl_length (mo_NoDupL _ _ _ M) Inc2).
rewrite length_map in A1, A2; lia.
Qed.

(** ** 単純閉路の場合 *)

Section Cycle.

Variables (c0 g : Circuit).
Hypothesis Hc0 : In c0 C.
Hypothesis Hg : In g C.
Hypothesis Ne : c0 <> g.
Hypothesis Cov0 : forall l, In l L -> LIn l c0.
Hypothesis Covg : forall l, In l L -> LIn l g.

Lemma two_faces (c : Circuit) : In c C -> c = c0 \/ c = g.
Proof.
intro Hc; destruct c as [| d c'] eqn:Ec; [exfalso; assert (Le := mo_len _ _ _ M _ Hc); simpl in Le; lia |].
rewrite <- Ec in Hc |- *.
assert (Hd : In d c) by (rewrite Ec; now left).
assert (dL := mo_CL _ _ _ M c d Hc Hd).
assert (Uniq : forall c', In c' C -> In d c' -> c = c') by (intros c'' H' Hx; exact (mo_uniq _ _ _ M c c'' d Hc H' Hd Hx)).
destruct (LIn_cases _ _ (LIn_mono_any d L c0 dL Cov0)) as [X | X]; [left; exact (Uniq c0 Hc0 X) |].
destruct (LIn_cases _ _ (LIn_mono_any d L g dL Covg)) as [Y | Y]; [right; exact (Uniq g Hg Y) |].
exfalso; apply Ne, (mo_uniq _ _ _ M c0 g (reverse d) Hc0 Hg X Y).
Qed.

Lemma len_C2 : length C = 2.
Proof.
assert (N2 : NoDup [c0; g]) by (constructor; [intros [E | []]; congruence | constructor; [intros [] | constructor]]).
assert (I1 : incl [c0; g] C) by (intros c [<- | [<- | []]]; assumption).
assert (I2 : incl C [c0; g]) by (intros c H; destruct (two_faces c H) as [-> | ->]; [left | right; left]; reflexivity).
assert (A1 := NoDup_incl_length N2 I1); assert (A2 := NoDup_incl_length (mo_NoDupC _ _ _ M) I2).
simpl in A1, A2; lia.
Qed.

Lemma len_PL : length P = length L.
Proof. assert (E := len_C2); lia. Qed.

Lemma g_cover (p : Point) : In p P -> In p (map fst g).
Proof.
intro Hp; destruct (mo_PL _ _ _ M p Hp) as [l [Hl Hpl]].
assert (Ends : exists d, In d g /\ (p = fst d \/ p = snd d)).
{ destruct (LIn_cases _ _ (Covg l Hl)) as [X | X]; [exists l; split; [exact X | destruct Hpl; [left | right]; congruence] |].
  exists (reverse l); split; [exact X | destruct l; unfold InPL, reverse in *; simpl in *; destruct Hpl; [right | left]; congruence]. }
destruct Ends as [d [Hd [-> | ->]]]; [apply in_map, Hd |].
destruct (exists_next g d (mo_len _ _ _ M g Hg) Hd) as [d' Hn].
rewrite (mo_closed _ _ _ M g d d' Hg Hn); apply in_map, (proj2 (cyc_next_in _ _ _ Hn)).
Qed.

Lemma g_simple : NoDup (map fst g).
Proof.
apply (NoDup_incl_NoDup (mo_NoDupP _ _ _ M)); [| intros p Hp; apply g_cover, Hp].
assert (E1 := face_len g Hg Covg); assert (E2 := len_PL); rewrite length_map; unfold Line, Point, Circuit in *; lia.
Qed.

Lemma c0_rev : Rot c0 (reverse_linelist g).
Proof.
destruct (list_case g) as [Eg | [d [X Eg]]]; [exfalso; assert (Le := mo_len _ _ _ M _ Hg); rewrite Eg in Le; simpl in Le; lia |].
assert (Hd : In d g) by (rewrite Eg; now left).
assert (NX : X <> []).
{ intro E; assert (Le := mo_len _ _ _ M _ Hg); rewrite Eg, E in Le; simpl in Le; lia. }
assert (Wk : walk (fst d) g (fst d)).
{ rewrite Eg; split; [reflexivity |]. apply (closed_rest_walk g); [intros u v H; exact (mo_closed _ _ _ M g u v Hg H) | rewrite Eg; constructor | exact NX]. }
assert (NDF := g_simple).
assert (Nz : ~ In (fst d) (tl (map fst g))) by (rewrite Eg in NDF |- *; simpl in *; apply NoDup_cons_iff in NDF; tauto).
assert (Iout : forall p, In p (tl (map fst g)) -> forall l, In l L -> InPL p l -> LIn l g) by (intros; apply Covg; assumption).
assert (NDrF : NoDup (reverse_linelist g)).
{ unfold reverse_linelist; apply NoDup_rev, NoDup_map_inj; [| exact (mo_nodupc _ _ _ M g Hg)].
  intros a b Eab; rewrite <- (reverse_reverse' a), Eab; apply reverse_reverse'. }
destruct (@exists_last _ g ltac:(rewrite Eg; discriminate)) as [g' [t Et]].
assert (HrF : reverse_linelist g = reverse t :: reverse_linelist g') by (rewrite Et, reverse_linelist_snoc; reflexivity).
assert (Hrt : In (reverse t) c0).
{ assert (Ht : In t g) by (rewrite Et; apply in_or_app; right; now left).
  destruct (mo_dart _ _ _ M (reverse t) (LIn_reverse _ _ (mo_CL _ _ _ M g t Hg Ht))) as [c [Hc It]].
  destruct (two_faces c Hc) as [-> | ->]; [exact It | exfalso; exact (TS g t Hg Ht It)]. }
destruct (chain_rot c0 (reverse_linelist g) (mo_nodupc _ _ _ M c0 Hc0) NDrF ltac:(rewrite HrF; discriminate) ltac:(rewrite HrF; exact Hrt)) as [U R].
{ intros a b H Ha.
  assert (H' : adj g (reverse b) (reverse a)) by (apply reverse_linelist_adj in H; rewrite reverse_linelist_involutive in H; exact H).
  assert (X1 := face_next_rev P L C M TS (fst d) (fst d) g Wk NDF Nz Iout (reverse b) (reverse a) c0 H' Hc0).
  rewrite !reverse_reverse' in X1; exact (X1 Ha). }
assert (EU : U = []).
{ assert (Le := Permutation_length (RotPerm _ _ R)). rewrite length_app, (face_len c0 Hc0 Cov0) in Le.
  unfold reverse_linelist in Le; rewrite length_rev, length_map, (face_len g Hg Covg) in Le.
  destruct U; [reflexivity | simpl in Le; unfold Line, Point in *; lia]. }
rewrite EU, app_nil_r in R; exact R.
Qed.

End Cycle.

(** ** 場合分け *)

Record ear_data (y z : Point) (F U W : list Line) (n1 n2 : Circuit) : Prop := {
  ed_walk : walk y F z;
  ed_ne : F <> [];
  ed_nd : NoDup (map fst F);
  ed_z : ~ In z (tl (map fst F));
  ed_loop : y = z -> 3 <= length F;
  ed_out : forall p, In p (tl (map fst F)) -> forall l, In l L -> InPL p l -> LIn l F;
  ed_L : forall d, In d F -> LIn d L;
  ed_n1 : In n1 C;
  ed_n2 : In n2 C;
  ed_ne12 : n1 <> n2;
  ed_R1 : Rot n1 (F ++ U);
  ed_R2 : Rot n2 (reverse_linelist F ++ W);
  ed_UW : U ++ W <> [];
  ed_share : forall d, In d U -> ~ In (reverse d) W;
  ed_map : MapOK (P' P F) (L' L F) (C' C U W n1 n2);
  ed_sph : length (P' P F) + length (C' C U W n1 n2) = length (L' L F) + 2
}.

Lemma ear_from (h : Circuit) : In h C -> (exists l, In l L /\ ~ LIn l h) ->
  exists y z F U W n1 n2, ear_data y z F U W n1 n2 /\ n1 <> h /\ n2 <> h.
Proof.
intros Hh Ex.
destruct (ear_of_map P L C M Sph TS h Hh Ex) as [y [z [F [U [W [n1 [n2 R]]]]]]].
destruct R as (W0 & Fne & ND & Nz & Lp & Out & FL & Hn1 & Hn2 & Ne & R1 & R2 & UW & Sh & Mk & Sk).
exists y, z, F, U, W, n1, n2; split; [constructor; auto; intros d Hd; exact (proj1 (FL d Hd)) |].
destruct (list_case F) as [EF | [f1 [F1 EF]]]; [contradiction |].
assert (If1 : In f1 F) by (rewrite EF; now left).
split; intro E.
- apply (proj2 (FL f1 If1)), In_LIn; rewrite <- E; apply (RotIn_r f1 n1 (F ++ U)); [apply in_or_app; now left | exact R1].
- apply (proj2 (FL f1 If1)), In_LIn_rev; rewrite <- E; apply (RotIn_r _ n2 (reverse_linelist F ++ W)); [| exact R2].
  apply in_or_app; left; apply in_rll; rewrite reverse_reverse'; exact If1.
Qed.

Theorem map_cases (c0 : Circuit) : In c0 C ->
  (exists y z F U W n1 n2, ear_data y z F U W n1 n2 /\
     ((n1 <> c0 /\ n2 <> c0) \/ (n1 = c0 /\ W = []) \/ (n2 = c0 /\ U = []))) \/
  (exists g, In g C /\ g <> c0 /\ (forall c, In c C -> c = c0 \/ c = g) /\ NoDup (map fst g) /\
     Rot c0 (reverse_linelist g) /\ (forall l, In l L -> LIn l g) /\ length P = length L).
Proof.
intro Hc0.
destruct (Exists_dec (fun l => ~ LIn l c0) L (fun l => match LIn_dec l c0 with left Y => right (fun N => N Y) | right N => left N end)) as [Y | N0].
- left; apply Exists_exists in Y.
  destruct (ear_from c0 Hc0 Y) as [y [z [F [U [W [n1 [n2 [D [N1 N2]]]]]]]]].
  exists y, z, F, U, W, n1, n2; split; [exact D | left; split; assumption].
- assert (Cov0 : forall l, In l L -> LIn l c0).
  { intros l Hl; destruct (LIn_dec l c0) as [X | X]; [exact X |]; exfalso; apply N0, Exists_exists; exists l; tauto. }
  destruct (list_case c0) as [E0 | [d [X E0]]]; [exfalso; assert (Le := mo_len _ _ _ M _ Hc0); rewrite E0 in Le; simpl in Le; lia |].
  assert (Hd : In d c0) by (rewrite E0; now left).
  destruct (mo_dart _ _ _ M (reverse d) (LIn_reverse _ _ (mo_CL _ _ _ M c0 d Hc0 Hd))) as [g [Hg Ig]].
  assert (Ne : c0 <> g) by (intro E; subst g; exact (TS c0 d Hc0 Hd Ig)).
  destruct (Exists_dec (fun l => ~ LIn l g) L (fun l => match LIn_dec l g with left Y => right (fun N => N Y) | right N => left N end)) as [Y | N1].
  + left; apply Exists_exists in Y.
    destruct (ear_from g Hg Y) as [y [z [F [U [W [n1 [n2 [D [Ng1 Ng2]]]]]]]]].
    exists y, z, F, U, W, n1, n2; split; [exact D |].
    assert (ND1 := Permutation_NoDup (RotPerm _ _ (ed_R1 _ _ _ _ _ _ _ D)) (mo_nodupc _ _ _ M _ (ed_n1 _ _ _ _ _ _ _ D))).
    assert (ND2 := Permutation_NoDup (RotPerm _ _ (ed_R2 _ _ _ _ _ _ _ D)) (mo_nodupc _ _ _ M _ (ed_n2 _ _ _ _ _ _ _ D))).
    assert (In1 : forall x, In x n1 <-> In x (F ++ U)) by (intro x; split; intro H;
      [apply (Permutation_in _ (RotPerm _ _ (ed_R1 _ _ _ _ _ _ _ D)) H) | apply (RotIn_r _ _ _ H (ed_R1 _ _ _ _ _ _ _ D))]).
    assert (In2 : forall x, In x n2 <-> In x (reverse_linelist F ++ W)) by (intro x; split; intro H;
      [apply (Permutation_in _ (RotPerm _ _ (ed_R2 _ _ _ _ _ _ _ D)) H) | apply (RotIn_r _ _ _ H (ed_R2 _ _ _ _ _ _ _ D))]).
    assert (Ne12 := ed_ne12 _ _ _ _ _ _ _ D).
    destruct (list_eq_dec eq_dline_dec n1 c0) as [E1 | E1]; [right; left | destruct (list_eq_dec eq_dline_dec n2 c0) as [E2 | E2]; [right; right | left; split; assumption]].
    * split; [exact E1 |]. destruct (list_case W) as [EW | [d1 [W' EW]]]; [exact EW | exfalso].
      assert (Hd1 : In d1 W) by (rewrite EW; now left).
      assert (dn2 : In d1 n2) by (apply In2, in_or_app; now right).
      destruct (LIn_cases _ _ (LIn_mono_any d1 L c0 (mo_CL _ _ _ M _ d1 (ed_n2 _ _ _ _ _ _ _ D) dn2) Cov0)) as [X' | X'].
      -- apply Ne12, (mo_uniq _ _ _ M n1 n2 d1 (ed_n1 _ _ _ _ _ _ _ D) (ed_n2 _ _ _ _ _ _ _ D)); [rewrite E1; exact X' | exact dn2].
      -- rewrite <- E1 in X'; apply In1, in_app_or in X'; destruct X' as [X' | X'].
         ++ apply (nodup_app_disj _ _ ND2 d1); [apply in_rll, X' | exact Hd1].
         ++ apply (ed_share _ _ _ _ _ _ _ D _ X'); rewrite reverse_reverse'; exact Hd1.
    * split; [exact E2 |]. destruct (list_case U) as [EU | [d1 [U' EU]]]; [exact EU | exfalso].
      assert (Hd1 : In d1 U) by (rewrite EU; now left).
      assert (dn1 : In d1 n1) by (apply In1, in_or_app; now right).
      destruct (LIn_cases _ _ (LIn_mono_any d1 L c0 (mo_CL _ _ _ M _ d1 (ed_n1 _ _ _ _ _ _ _ D) dn1) Cov0)) as [X' | X'].
      -- apply Ne12, (mo_uniq _ _ _ M n1 n2 d1 (ed_n1 _ _ _ _ _ _ _ D) (ed_n2 _ _ _ _ _ _ _ D)); [exact dn1 | rewrite E2; exact X'].
      -- rewrite <- E2 in X'; apply In2, in_app_or in X'; destruct X' as [X' | X'].
         ++ assert (X2 := proj1 (in_rll F (reverse d1)) X'); rewrite reverse_reverse' in X2. exact (nodup_app_disj _ _ ND1 d1 X2 Hd1).
         ++ exact (ed_share _ _ _ _ _ _ _ D d1 Hd1 X').
  + assert (Covg : forall l, In l L -> LIn l g).
    { intros l Hl; destruct (LIn_dec l g) as [X' | X']; [exact X' |]; exfalso; apply N1, Exists_exists; exists l; tauto. }
    right; exists g; split; [exact Hg |]; split; [intro E; apply Ne; symmetry; exact E |].
    split; [exact (two_faces c0 g Hc0 Hg Ne Cov0 Covg) |].
    split; [exact (g_simple c0 g Hc0 Hg Ne Cov0 Covg) |].
    split; [exact (c0_rev c0 g Hc0 Hg Ne Cov0 Covg) |].
    split; [exact Covg | exact (len_PL c0 g Hc0 Hg Ne Cov0 Covg)].
Qed.

End Cases.
