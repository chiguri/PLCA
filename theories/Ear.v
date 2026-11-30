(** * グラフの耳分解：最後の耳

    平面性とは無関係なグラフの補題。Line の列 G を（向きを無視した）グラフとみる。
    G が連結で橋がなく、H ⊆ G も連結で橋がないとき、H ≠ G なら、
    H を含む G の部分 H' と、H' に対する耳 F（H' の点から H' の点への道で、途中の点は H' に触れない）で、
    G = H' ∪ F、H' も連結で橋がないものがある（[last_ear]）。
    F の途中の点に触れる G の Line は F のものだけ（次数 2）になる。 *)

From Stdlib Require Import List Arith Lia Wf_nat.
From PLCA Require Import EqIn PLCAobject PLCAvertex Graph MapEuler Split Components.
Import ListNotations.

(** ** 基本の定義 *)

(** 点 p が Line の列 S のどれかに乗っている *)
Definition touch (S : list Line) (p : Point) : Prop := exists l, In l S /\ InPL p l.

Lemma touch_dec (S : list Line) (p : Point) : {touch S p} + {~ touch S p}.
Proof.
destruct (Exists_dec (InPL p) S) as [Y | N].
- intro l; unfold InPL; destruct (Nat.eq_dec (fst l) p), (Nat.eq_dec (snd l) p); tauto.
- left; apply Exists_exists in Y; exact Y.
- right; intro H; apply N, Exists_exists, H.
Defined.

Lemma LIn_dec (l : Line) (S : list Line) : {LIn l S} + {~ LIn l S}.
Proof. exact (eq_lin_dec l S). Defined.

(** Line l と（向きを無視して）同じものを除く *)
Definition rem_ul (l : Line) (S : list Line) : list Line :=
  filter (fun x => if eq_uline_dec x l then false else true) S.

Lemma In_rem_ul (l x : Line) (S : list Line) : In x (rem_ul l S) <-> In x S /\ ~ eq_ul x l.
Proof. unfold rem_ul; rewrite filter_In; destruct (eq_uline_dec x l); split; intuition congruence. Qed.

Definition conn_on (S : list Line) : Prop := forall p q, touch S p -> touch S q -> gconn S p q.
Definition bridgeless_on (S : list Line) : Prop := forall l, In l S -> gconn (rem_ul l S) (fst l) (snd l).

Lemma eq_ul_sym' (a b : Line) : eq_ul a b -> eq_ul b a.
Proof. apply eq_ul_sym. Qed.

Lemma eq_ul_cases (a b : Line) : eq_ul a b <-> b = a \/ b = reverse a.
Proof. apply eq_ul_iff. Qed.

Lemma LIn_touch (S : list Line) (d : Line) (p : Point) : LIn d S -> InPL p d -> touch S p.
Proof.
intros H Hp; apply LIn_cases in H; destruct H as [H | H]; [exists d; tauto |].
exists (reverse d); split; [exact H | destruct d; unfold InPL, reverse in *; simpl in *; tauto].
Qed.

Lemma gconn_LIn (S : list Line) (d : Line) : LIn d S -> gconn S (fst d) (snd d).
Proof.
intro H; apply LIn_cases in H; apply (g_step _ _ (snd d)); [| constructor].
destruct H as [H | H]; [left; destruct d; exact H | right; destruct d; exact H].
Qed.

Lemma gconn_incl (S S' : list Line) : (forall x, In x S -> In x S') -> forall p q, gconn S p q -> gconn S' p q.
Proof. apply gconn_mono. Qed.

(** ** walk の性質 *)

Lemma walk_app_inv (a b : Point) (X Y : list Line) : walk a (X ++ Y) b -> exists m, walk a X m /\ walk m Y b.
Proof.
revert a; induction X as [| d X IH]; intros a W; simpl in *; [exists a; split; [reflexivity | exact W] |].
destruct W as [E W]; destruct (IH _ W) as [m [W1 W2]]; exists m; split; [split; assumption | exact W2].
Qed.

Lemma walk_points (S : list Line) (a b : Point) (F : list Line) :
  walk a F b -> (forall d, In d F -> LIn d S) ->
  forall d, In d F -> gconn S a (fst d) /\ gconn S a (snd d).
Proof.
revert a; induction F as [| d0 F IH]; intros a W HS d Hd; [destruct Hd |].
destruct W as [E W]; subst a.
assert (G0 := gconn_LIn S d0 (HS d0 (or_introl eq_refl))).
destruct Hd as [<- | Hd]; [split; [constructor | exact G0] |].
destruct (IH _ W (fun x H => HS x (or_intror H)) d Hd) as [G1 G2].
split; eapply gconn_trans; eassumption.
Qed.

Lemma walk_gconn' (S : list Line) (a b : Point) (F : list Line) :
  walk a F b -> (forall d, In d F -> LIn d S) -> gconn S a b.
Proof.
revert a; induction F as [| d F IH]; intros a W HS; simpl in W; [subst; constructor |].
destruct W as [<- W]; eapply gconn_trans; [apply gconn_LIn, HS; now left | apply IH; [exact W | intros; apply HS; now right]].
Qed.

(** 単純な道：出発点が互いに異なり、終点も出発点に現れない *)
Lemma simple_walk (E : list Line) (a b : Point) :
  gconn E a b -> exists F, walk a F b /\ (forall d, In d F -> LIn d E) /\ NoDup (map fst F ++ [b]).
Proof.
induction 1 as [p | p q r He G IH].
- exists []; split; [reflexivity | split; [intros _ [] | constructor; [intros [] | constructor]]].
- destruct IH as [F [W [HE N]]].
  destruct (in_dec Nat.eq_dec p (map fst F ++ [r])) as [Hp | Hp].
  + (* p がすでに道にある：そこから先を使う *)
    apply in_app_or in Hp; destruct Hp as [Hp | [<- | []]].
    * apply in_map_iff in Hp; destruct Hp as [d [Ed Hd]].
      destruct (in_split _ _ Hd) as [F1 [F2 EF]]; subst F.
      exists (d :: F2); split; [| split].
      -- destruct (walk_app_inv _ _ _ _ W) as [m [_ W2]]; destruct W2 as [Em W2]; split; [exact Ed | exact W2].
      -- intros x Hx; apply HE, in_or_app; right; exact Hx.
      -- rewrite map_app in N; rewrite <- app_assoc in N; apply nodup_app_r in N; exact N.
    * exists []; split; [reflexivity | split; [intros _ [] | constructor; [intros [] | constructor]]].
  + exists ((p, q) :: F); split; [| split].
    * split; [reflexivity | exact W].
    * intros x [<- | Hx]; [destruct He as [He | He]; [apply In_LIn, He | apply In_LIn_rev, He] | apply HE, Hx].
    * simpl; constructor; [exact Hp | exact N].
Qed.

(** 性質 S の点から S でない点へつながっていれば、境目の Line がある *)
Lemma crossing (E : list Line) (S : Point -> Prop) (Sdec : forall p, {S p} + {~ S p}) (p q : Point) :
  gconn E p q -> S p -> ~ S q -> exists a b, LIn (a, b) E /\ S a /\ ~ S b.
Proof.
induction 1 as [p | p q' r He G IH]; intros Sp Sq; [contradiction |].
destruct (Sdec q') as [Y | N].
- exact (IH Y Sq).
- exists p, q'; split; [| tauto].
  destruct He as [He | He]; [apply In_LIn, He | apply (In_LIn_rev (p, q')), He].
Qed.

(** 最初に性質 S を満たす点までの部分 *)
Lemma first_hit (S : Point -> Prop) (Sdec : forall p, {S p} + {~ S p}) (a b : Point) (F : list Line) :
  walk a F b -> S b -> exists F1 F2 t, F = F1 ++ F2 /\ walk a F1 t /\ S t /\ forall p, In p (map fst F1) -> ~ S p.
Proof.
revert a; induction F as [| d F IH]; intros a W Sb.
- simpl in W; subst; exists [], [], b; repeat split; auto; intros _ [].
- destruct (Sdec a) as [Y | N].
  + exists [], (d :: F), a; repeat split; auto; intros _ [].
  + destruct W as [Ed W]. destruct (IH _ W Sb) as [F1 [F2 [t [EF [W1 [St Np]]]]]].
    exists (d :: F1), F2, t; split; [rewrite EF; reflexivity |]; split; [split; assumption |]; split; [exact St |].
    intros p [<- | Hp]; [rewrite Ed; exact N | exact (Np p Hp)].
Qed.

(** ** 耳 *)

Record ear (H G : list Line) (y z : Point) (F : list Line) : Prop := {
  e_walk : walk y F z;
  e_ne : F <> [];
  e_nd : NoDup (map fst F);
  e_z : ~ In z (tl (map fst F));
  e_loop : y = z -> 3 <= length F;
  e_y : touch H y;
  e_zH : touch H z;
  e_int : forall p, In p (tl (map fst F)) -> ~ touch H p;
  e_G : forall d, In d F -> LIn d G;
  e_H : forall d, In d F -> ~ LIn d H
}.

Section Ears.

Variable G : list Line.
Hypothesis G_conn : conn_on G.
Hypothesis G_bl : bridgeless_on G.
Hypothesis G_noloop : forall l, In l G -> fst l <> snd l.

Lemma G_noloop' (d : Line) : LIn d G -> fst d <> snd d.
Proof.
intro H; apply LIn_cases in H; destruct H as [H | H]; [exact (G_noloop d H) |].
assert (N := G_noloop _ H); destruct d; unfold reverse in N; simpl in *; congruence.
Qed.

Lemma rem_ul_rev (l : Line) (S : list Line) : forall x, In x (rem_ul (reverse l) S) <-> In x (rem_ul l S).
Proof.
intro x; rewrite !In_rem_ul.
assert (U : eq_ul l (reverse l)) by (constructor 2; reflexivity).
split; intros [H N]; split; auto; intro E; apply N.
- exact (eq_ul_trans _ _ _ E U).
- exact (eq_ul_trans _ _ _ E (eq_ul_sym _ _ U)).
Qed.

Lemma G_bl' (d : Line) : LIn d G -> gconn (rem_ul d G) (fst d) (snd d).
Proof.
intro H; apply LIn_cases in H; destruct H as [H | H]; [exact (G_bl d H) |].
assert (Gr := G_bl _ H).
apply gconn_sym; apply (gconn_incl (rem_ul (reverse d) G)); [intros x Hx; apply rem_ul_rev, Hx |].
destruct d; exact Gr.
Qed.

(** 耳の存在 *)
Lemma ear_exists (H : list Line) :
  (forall d, In d H -> LIn d G) -> H <> [] -> (exists l, In l G /\ ~ LIn l H) ->
  exists y z F, ear H G y z F.
Proof.
intros HG Hne [l0 [Hl0 Nl0]].
(* H の外の Line で、少なくとも一方の端が H に触れるもの e = (u, w)（u が H に触れる） *)
assert (Ex : exists u w, LIn (u, w) G /\ ~ LIn (u, w) H /\ touch H u).
{ destruct (touch_dec H (fst l0)) as [T1 | T1]; [exists (fst l0), (snd l0); destruct l0; split; [apply In_LIn, Hl0 | auto] |].
  destruct (touch_dec H (snd l0)) as [T2 | T2].
  - exists (snd l0), (fst l0); split; [apply (In_LIn_rev (snd l0, fst l0)); destruct l0; exact Hl0 |]; split; [| exact T2].
    intro N; apply Nl0; destruct l0; apply LIn_reverse in N; exact N.
  - destruct H as [| h H']; [congruence |].
    assert (Th : touch (h :: H') (fst h)) by (exists h; split; [now left | left; reflexivity]).
    assert (Tg : touch G (fst h)) by (apply (LIn_touch G h); [apply HG; now left | left; reflexivity]).
    assert (Tg0 : touch G (fst l0)) by (exists l0; split; [exact Hl0 | left; reflexivity]).
    destruct (crossing G (touch (h :: H')) (touch_dec _) _ _ (G_conn _ _ Tg Tg0) Th T1) as [a [b [Hab [Ta Tb]]]].
    exists a, b; split; [exact Hab | split; [| exact Ta]].
    intro N; apply Tb, (LIn_touch _ (a, b)); [exact N | right; reflexivity]. }
destruct Ex as [u [w [HeG [HeH Tu]]]].
destruct (touch_dec H w) as [Tw | Tw].
- (* 両端が H に触れる：その 1 本が耳 *)
  exists u, w, [(u, w)]; constructor; simpl.
  + split; reflexivity.
  + discriminate.
  + repeat constructor; intros [].
  + intros [].
  + intro E; exfalso; exact (G_noloop' (u, w) HeG E).
  + exact Tu.
  + exact Tw.
  + intros _ [].
  + intros d [<- | []]; exact HeG.
  + intros d [<- | []]; exact HeH.
- (* w は H の外：G − e で w から u へ戻る道の、最初に H に触れるところまで *)
  assert (Gwu := gconn_sym _ _ _ (G_bl' (u, w) HeG)); simpl in Gwu.
  destruct (simple_walk _ _ _ Gwu) as [F [W [HF N]]].
  destruct (first_hit (touch H) (touch_dec H) _ _ _ W Tu) as [F1 [F2 [t [EF [W1 [Tt Np]]]]]].
  assert (F1ne : F1 <> []) by (intro E; subst F1; simpl in W1; subst t; contradiction).
  assert (HF1 : forall d, In d F1 -> LIn d (rem_ul (u, w) G)) by (intros d Hd; apply HF; rewrite EF; apply in_or_app; now left).
  assert (Sub : forall d, LIn d (rem_ul (u, w) G) -> LIn d G /\ ~ eq_ul d (u, w)).
  { intros d Hd; apply LIn_cases in Hd; destruct Hd as [Hd | Hd]; apply In_rem_ul in Hd; destruct Hd as [Hd Nd].
    - split; [apply In_LIn, Hd | exact Nd].
    - split; [apply In_LIn_rev, Hd |]. intro E; apply Nd; apply eq_ul_cases in E; apply eq_ul_cases.
      destruct E as [E | E]; [right; rewrite <- E, reverse_reverse'; reflexivity | left; exact E]. }
  assert (ND1 : NoDup (map fst F1)) by (rewrite EF, map_app, <- app_assoc in N; exact (nodup_app_l _ _ N)).
  exists u, t, ((u, w) :: F1); constructor; simpl.
  + split; [reflexivity | exact W1].
  + discriminate.
  + constructor; [intro Hu; exact (Np u Hu Tu) | exact ND1].
  + intro Ht; exact (Np t Ht Tt).
  + intro E; subst t.
    destruct F1 as [| d1 [| d2 F1']]; [congruence | | simpl; lia].
    exfalso; destruct W1 as [E1 E2]; simpl in E2.
    destruct (Sub d1 (HF1 d1 (or_introl eq_refl))) as [_ Nd]; apply Nd, eq_ul_cases; right.
    destruct d1; simpl in *; subst; reflexivity.
  + exact Tu.
  + exact Tt.
  + exact Np.
  + intros d [<- | Hd]; [exact HeG | exact (proj1 (Sub d (HF1 d Hd)))].
  + intros d [<- | Hd]; [exact HeH |].
    intro Hd'; apply (Np (fst d)); [apply in_map, Hd | apply (LIn_touch H d); [exact Hd' | left; reflexivity]].
Qed.

End Ears.

(** ** 耳の Line は（向きを無視しても）互いに異なる *)

Lemma nd_fst (A B : list Line) (e x : Line) : NoDup (map fst (A ++ e :: B)) -> In x (A ++ B) -> fst x <> fst e.
Proof.
intros N Hx E; rewrite map_app in N; simpl in N; apply NoDup_remove_2 in N; apply N.
rewrite <- E, <- map_app; apply in_map, Hx.
Qed.

Lemma ear_ul_distinct (y z : Point) (F : list Line) :
  walk y F z -> NoDup (map fst F) -> ~ In z (tl (map fst F)) -> (y = z -> 3 <= length F) ->
  forall A B d x, F = A ++ d :: B -> In x (A ++ B) -> ~ eq_ul x d.
Proof.
intros W N Nz Lp A B d x EF Hx U.
assert (Nf := nd_fst A B d x ltac:(rewrite <- EF; exact N) Hx).
apply eq_ul_cases in U; destruct U as [<- | Ed]; [apply Nf; reflexivity |].
(* x = reverse d *)
assert (Fx : fst x = snd d) by (rewrite Ed; destruct x; reflexivity).
assert (Sx : snd x = fst d) by (rewrite Ed; destruct x; reflexivity).
rewrite EF in W. destruct (walk_app_inv _ _ _ _ W) as [m [WA [Em WB]]].
destruct B as [| d' B'].
- (* d が最後：snd d = z *)
  simpl in WB; rewrite app_nil_r in Hx.
  destruct (in_split _ _ Hx) as [A1 [A2 EA]].
  destruct A1 as [| a1 A1].
  + (* x が F の最初：y = fst x = snd d = z *)
    simpl in EA; subst A.
    destruct WA as [Ey WA].
    destruct A2 as [| a2 A2].
    * simpl in WA; assert (Ly := Lp ltac:(rewrite <- Ey, Fx, WB; reflexivity)). rewrite EF in Ly; simpl in Ly; lia.
    * destruct WA as [Ea2 _]. apply (nd_fst (x :: a2 :: A2) [] d a2); [rewrite <- EF; exact N | simpl; tauto |].
      rewrite Ea2, Sx; reflexivity.
  + apply Nz. rewrite EF, EA, <- WB, <- Fx; simpl.
    apply in_map, in_or_app; left; apply in_or_app; right; now left.
- (* d の次が d' *)
  destruct WB as [Ed' WB].
  assert (Hx' : x = d' \/ In x (A ++ B')).
  { apply in_app_or in Hx; destruct Hx as [H | [H | H]]; [right; apply in_or_app; now left | left; congruence | right; apply in_or_app; now right]. }
  destruct Hx' as [-> | Hx'].
  + destruct B' as [| d'' B''].
    * simpl in WB. destruct A as [| a A'].
      -- simpl in WA. assert (Ly := Lp ltac:(rewrite WA, <- Em, <- Sx; exact WB)). rewrite EF in Ly; simpl in Ly; lia.
      -- apply Nz. rewrite EF, <- WB, Sx; simpl.
         apply in_map, in_or_app; right; now left.
    * destruct WB as [Ed'' _].
      apply (nd_fst A (d' :: d'' :: B'') d d''); [rewrite <- EF; exact N | apply in_or_app; right; right; now left |].
      rewrite Ed'', Sx; reflexivity.
  + apply (nd_fst (A ++ [d]) B' d' x); [rewrite <- app_assoc; simpl; rewrite <- EF; exact N | rewrite <- app_assoc; simpl |].
    * apply in_app_or in Hx'; apply in_or_app; destruct Hx'; [now left | right; now right].
    * rewrite Fx, Ed'; reflexivity.
Qed.

(** ** 耳を足しても連結で橋がない *)

Lemma touch_app (S T : list Line) (p : Point) : touch (S ++ T) p -> touch S p \/ touch T p.
Proof. intros [l [Hl Hp]]; apply in_app_or in Hl; destruct Hl; [left | right]; exists l; tauto. Qed.

Section Extend.

Variables (G H : list Line) (y z : Point) (F : list Line).
Hypothesis E : ear H G y z F.
Hypothesis Hc : conn_on H.
Hypothesis Hb : bridgeless_on H.

Lemma F_sub (d : Line) : In d F -> LIn d (F ++ H).
Proof. intro Hd; apply In_LIn, in_or_app; now left. Qed.

Lemma to_y (p : Point) : touch (F ++ H) p -> gconn (F ++ H) p y.
Proof.
intro T; apply touch_app in T; destruct T as [[d [Hd Hp]] | T].
- destruct (walk_points (F ++ H) y z F (e_walk _ _ _ _ _ E) F_sub d Hd) as [G1 G2].
  apply gconn_sym; destruct Hp as [<- | <-]; assumption.
- apply (gconn_incl H); [intros; apply in_or_app; now right |].
  exact (Hc p y T (e_y _ _ _ _ _ E)).
Qed.

Lemma ext_conn : conn_on (F ++ H).
Proof. intros p q Tp Tq; exact (gconn_trans _ _ _ _ (to_y p Tp) (gconn_sym _ _ _ (to_y q Tq))). Qed.

Lemma F_not_ul_H (d l : Line) : In d F -> In l H -> ~ eq_ul d l.
Proof. intros Hd Hl U; apply (e_H _ _ _ _ _ E d Hd), (In_LIn_eq_ul d l H Hl U). Qed.

Lemma ext_bl : bridgeless_on (F ++ H).
Proof.
intros l Hl; apply in_app_or in Hl; destruct Hl as [Hl | Hl].
- destruct (in_split _ _ Hl) as [A [B EF]].
  assert (W := e_walk _ _ _ _ _ E); rewrite EF in W.
  destruct (walk_app_inv _ _ _ _ W) as [m [WA [Em WB]]]; subst m.
  assert (Dist := ear_ul_distinct y z F (e_walk _ _ _ _ _ E) (e_nd _ _ _ _ _ E) (e_z _ _ _ _ _ E) (e_loop _ _ _ _ _ E) A B l).
  assert (Sub : forall x, In x (A ++ B) \/ In x H -> In x (rem_ul l (F ++ H))).
  { intros x Hx; apply In_rem_ul; split.
    - rewrite EF; destruct Hx as [Hx | Hx]; apply in_or_app; [left | now right].
      apply in_app_or in Hx; apply in_or_app; destruct Hx; [now left | right; now right].
    - destruct Hx as [Hx | Hx]; [exact (Dist x EF Hx) |].
      intro U; apply (F_not_ul_H l x Hl Hx), eq_ul_sym, U. }
  assert (S1 : forall x, In x A -> LIn x (rem_ul l (F ++ H))) by (intros; apply In_LIn, Sub; left; apply in_or_app; now left).
  assert (S2 : forall x, In x B -> LIn x (rem_ul l (F ++ H))) by (intros; apply In_LIn, Sub; left; apply in_or_app; now right).
  eapply gconn_trans; [apply gconn_sym, (walk_gconn' _ y (fst l) A WA S1) |].
  eapply gconn_trans; [| apply gconn_sym, (walk_gconn' _ (snd l) z B WB S2)].
  apply (gconn_incl H); [intros x Hx; apply Sub; now right |].
  apply Hc; [exact (e_y _ _ _ _ _ E) | exact (e_zH _ _ _ _ _ E)].
- apply (gconn_incl (rem_ul l H)); [| exact (Hb l Hl)].
  intros x Hx; apply In_rem_ul in Hx; apply In_rem_ul; split; [apply in_or_app; right; tauto | tauto].
Qed.

End Extend.

(** ** 最後の耳 *)

Section Last.

Variable G : list Line.
Hypothesis G_conn : conn_on G.
Hypothesis G_bl : bridgeless_on G.
Hypothesis G_noloop : forall l, In l G -> fst l <> snd l.

Definition mu (S : list Line) : nat := length (filter (fun l => if LIn_dec l S then false else true) G).

Lemma filter_lt {X : Type} (f f' : X -> bool) (K : list X) :
  (forall x, In x K -> f' x = true -> f x = true) -> (exists x, In x K /\ f x = true /\ f' x = false) ->
  length (filter f' K) < length (filter f K).
Proof.
induction K as [| a K IH]; intros Mono [x [Hx [F1 F2]]]; [destruct Hx |].
assert (Le : length (filter f' K) <= length (filter f K)).
{ clear - Mono; induction K as [| b K IH]; simpl; [lia |].
  assert (M1 := Mono b (or_intror (or_introl eq_refl))).
  destruct (f' b), (f b); simpl; try (specialize (M1 eq_refl); discriminate);
    (apply le_n_S || apply le_S || idtac); apply IH; intros; apply Mono; simpl in *; tauto. }
simpl; destruct Hx as [<- | Hx].
- rewrite F1, F2; simpl; lia.
- destruct (f' a) eqn:E1; [rewrite (Mono a (or_introl eq_refl) E1); simpl; apply le_n_S |];
    [| destruct (f a); simpl; [apply le_S |]];
    apply IH; try (intros; apply Mono; [now right | assumption]); exists x; tauto.
Qed.

Lemma LIn_eq_ul (a b : Line) (K : list Line) : eq_ul a b -> LIn a K -> LIn b K.
Proof. intros U H; exact (eq_lin_elem _ _ _ U H). Qed.

Lemma mu_lt (H : list Line) (y z : Point) (F : list Line) : ear H G y z F -> mu (F ++ H) < mu H.
Proof.
intro E; unfold mu; apply filter_lt.
- intros x _; destruct (LIn_dec x (F ++ H)) as [Y | N], (LIn_dec x H) as [Y' | N']; auto; try discriminate.
  intros _; exfalso; apply N, lin_or_app; now right.
- destruct F as [| d0 F'] eqn:EF; [exfalso; exact (e_ne _ _ _ _ _ E eq_refl) |].
  assert (Hd0 := e_G _ _ _ _ _ E d0 ltac:(now left)).
  assert (Nd0 := e_H _ _ _ _ _ E d0 ltac:(now left)).
  destruct (LIn_cases _ _ Hd0) as [I | I]; [exists d0 | exists (reverse d0)]; split; [exact I | | exact I |].
  + destruct (LIn_dec d0 H) as [Y | _]; [contradiction |]; split; [reflexivity |].
    destruct (LIn_dec d0 ((d0 :: F') ++ H)) as [_ | N]; [reflexivity | exfalso; apply N, In_LIn; now left].
  + assert (U : eq_ul d0 (reverse d0)) by (constructor 2; reflexivity).
    destruct (LIn_dec (reverse d0) H) as [Y | _]; [exfalso; apply Nd0, (LIn_eq_ul _ _ _ (eq_ul_sym _ _ U) Y) |].
    split; [reflexivity |].
    destruct (LIn_dec (reverse d0) ((d0 :: F') ++ H)) as [_ | N]; [reflexivity |].
    exfalso; apply N, (LIn_eq_ul d0); [exact U | apply In_LIn; now left].
Qed.

Theorem last_ear_n (n : nat) : forall H, mu H = n ->
  (forall d, In d H -> LIn d G) -> H <> [] -> conn_on H -> bridgeless_on H -> (exists l, In l G /\ ~ LIn l H) ->
  exists H' y z F, (forall d, In d H -> In d H') /\ (forall d, In d H' -> LIn d G) /\
    conn_on H' /\ bridgeless_on H' /\ ear H' G y z F /\ (forall l, In l G -> LIn l H' \/ LIn l F).
Proof.
induction n as [n IH] using lt_wf_ind; intros H En HG Hne Hc Hb Ex.
destruct (ear_exists G G_conn G_bl G_noloop H HG Hne Ex) as [y [z [F E]]].
destruct (Exists_dec (fun l => ~ LIn l (F ++ H)) G) as [Y | N].
- intro l; destruct (LIn_dec l (F ++ H)); tauto.
- apply Exists_exists in Y.
  destruct (IH (mu (F ++ H)) ltac:(rewrite <- En; apply (mu_lt H y z F E)) (F ++ H) eq_refl) as [H' [y' [z' [F' [S1 R]]]]].
  + intros d Hd; apply in_app_or in Hd; destruct Hd; [exact (e_G _ _ _ _ _ E d H0) | apply HG; assumption].
  + destruct F; [exfalso; exact (e_ne _ _ _ _ _ E eq_refl) | discriminate].
  + exact (ext_conn G H y z F E Hc).
  + exact (ext_bl G H y z F E Hc Hb).
  + exact Y.
  + exists H', y', z', F'; split; [intros d Hd; apply S1, in_or_app; now right | exact R].
- exists H, y, z, F; split; [intros d Hd; exact Hd |]; split; [exact HG |]; split; [exact Hc |];
    split; [exact Hb |]; split; [exact E |].
  intros l Hl. destruct (LIn_dec l (F ++ H)) as [Y | Nl].
  + apply lin_app_or in Y; tauto.
  + exfalso; apply N, Exists_exists; exists l; tauto.
Qed.

Theorem last_ear (H : list Line) :
  (forall d, In d H -> LIn d G) -> H <> [] -> conn_on H -> bridgeless_on H -> (exists l, In l G /\ ~ LIn l H) ->
  exists H' y z F, (forall d, In d H -> In d H') /\ (forall d, In d H' -> LIn d G) /\
    conn_on H' /\ bridgeless_on H' /\ ear H' G y z F /\ (forall l, In l G -> LIn l H' \/ LIn l F).
Proof. exact (last_ear_n (mu H) H eq_refl). Qed.

End Last.
