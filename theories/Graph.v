(** * 有限グラフの基本補題：連結なら 辺の数 ≥ 点の数 − 1

    点は等号が決定可能な任意の型 V（PLCA の Point = nat や、成分と Area を並べた和型）、
    辺は点の組（向きは無視、多重辺・自己ループも許す）。
    PLCA の Line のグラフと、成分と Area を Circuit で結んだグラフの両方に使う。 *)

From Stdlib Require Import List Arith Lia.
Import ListNotations.

Section GraphV.

Context {V : Type}.
Variable V_dec : forall x y : V, {x = y} + {x <> y}.

Section Graph.

Variable E : list (V * V).

(** 辺をたどって p から q へ行ける *)
Inductive gconn : V -> V -> Prop :=
| g_refl : forall p, gconn p p
| g_step : forall p q r, (In (p, q) E \/ In (q, p) E) -> gconn q r -> gconn p r.

Lemma gconn_trans : forall p q r, gconn p q -> gconn q r -> gconn p r.
Proof. intros p q r H; induction H; intro; [assumption | eapply g_step; eauto]. Qed.

Lemma gconn_sym : forall p q, gconn p q -> gconn q p.
Proof.
induction 1; [constructor |].
apply (gconn_trans _ q); [assumption |]. apply (g_step q p p); [tauto | constructor].
Qed.

End Graph.

Definition gconnected (Vs : list V) (E : list (V * V)) : Prop :=
  forall p q, In p Vs -> In q Vs -> gconn E p q.

Lemma gconn_mono (E E' : list (V * V)) :
  (forall e, In e E -> In e E') -> forall p q, gconn E p q -> gconn E' p q.
Proof. intros H p q G; induction G; [constructor | eapply g_step; [| eauto]; firstorder]. Qed.

(** 辺 (a,b) を縮約する：b を a に付け替える *)
Definition ren (a b x : V) : V := if V_dec x b then a else x.
Definition ren_e (a b : V) (e : V * V) : V * V := (ren a b (fst e), ren a b (snd e)).

Lemma gconn_contract (a b : V) (E : list (V * V)) (p q : V) :
  gconn ((a, b) :: E) p q -> gconn (map (ren_e a b) E) (ren a b p) (ren a b q).
Proof.
induction 1 as [p | p q r H G IH]; [constructor |].
destruct H as [[E1 | H] | [E1 | H]].
- injection E1 as <- <-. unfold ren in *. destruct (V_dec b b) as [_ | N]; [| congruence].
  destruct (V_dec a b); exact IH.
- apply (g_step _ _ (ren a b q)); [left; apply (in_map (ren_e a b) _ _ H) | exact IH].
- injection E1 as <- <-. unfold ren in *. destruct (V_dec b b) as [_ | N]; [| congruence].
  destruct (V_dec a b); exact IH.
- apply (g_step _ _ (ren a b q)); [right; apply (in_map (ren_e a b) _ _ H) | exact IH].
Qed.

Lemma remove_length_NoDup (b : V) (Vs : list V) :
  NoDup Vs -> In b Vs -> S (length (remove V_dec b Vs)) = length Vs.
Proof.
intros Hnd Hb; induction Hnd as [| x Vs Hx Hnd IH]; [contradiction |].
simpl; destruct (V_dec b x) as [-> | N].
- rewrite notin_remove; auto.
- simpl; destruct Hb as [E | Hb]; [congruence | rewrite (IH Hb); reflexivity].
Qed.

Lemma NoDup_remove' (b : V) (Vs : list V) : NoDup Vs -> NoDup (remove V_dec b Vs).
Proof.
induction 1 as [| x Vs Hx Hnd IH]; simpl; [constructor |].
destruct (V_dec b x); [exact IH | constructor; [| exact IH]].
intro H; apply Hx; exact (proj1 (in_remove _ _ _ _ H)).
Qed.

Theorem connected_edges_n (n : nat) :
  forall E Vs, length E = n -> NoDup Vs ->
  (forall e, In e E -> In (fst e) Vs /\ In (snd e) Vs) ->
  gconnected Vs E -> length Vs <= S (length E).
Proof.
induction n as [| n IHn]; intros E Vs Hlen Hnd HE Hc;
  (destruct E as [| [a b] E]; simpl in Hlen; try discriminate).
- (* 辺がなければ点は高々 1 つ *)
  destruct Vs as [| p [| q Vs]]; simpl; try lia.
  assert (G := Hc p q ltac:(simpl; tauto) ltac:(simpl; tauto)).
  inversion G as [| p' q' r' H]; subst.
  + inversion Hnd; subst; exfalso; simpl in *; tauto.
  + destruct H as [[] | []].
- simpl.
  destruct (HE (a, b) ltac:(left; reflexivity)) as [Ha Hb]; simpl in Ha, Hb.
  destruct (V_dec a b) as [<- | Nab].
  + (* 自己ループは取り除くだけ *)
    assert (length Vs <= S (length E)); [| lia].
    apply (IHn E); auto.
    * intros e He; apply HE; right; exact He.
    * intros p q Hp Hq. assert (G := Hc p q Hp Hq). clear - G.
      induction G as [p | p q r H G IH]; [constructor |].
      destruct H as [[E1 | H] | [E1 | H]]; try (injection E1 as <- <-; exact IH);
        eapply g_step; eauto.
  + (* b を a に縮約する *)
    set (V' := remove V_dec b Vs).
    assert (HV : S (length V') = length Vs) by (apply remove_length_NoDup; auto).
    assert (length V' <= S (length (map (ren_e a b) E))); [| rewrite length_map in H; lia].
    apply (IHn (map (ren_e a b) E)); [rewrite length_map; lia | | |].
    * apply NoDup_remove'; exact Hnd.
    * intros e He; apply in_map_iff in He; destruct He as [e0 [<- He0]].
      destruct (HE e0 (or_intror He0)) as [H1 H2].
      unfold ren_e, ren; simpl; split;
        [destruct (V_dec (fst e0) b) as [Eq | Eq] | destruct (V_dec (snd e0) b) as [Eq | Eq]];
        try (apply in_in_remove; [intro; subst; contradiction | exact Ha]);
        apply in_in_remove; assumption.
    * intros p q Hp Hq.
      apply in_remove in Hp, Hq; destruct Hp as [Hp Np], Hq as [Hq Nq].
      assert (G := gconn_contract a b E p q (Hc p q Hp Hq)).
      unfold ren in G; destruct (V_dec p b); [contradiction |]; destruct (V_dec q b); [contradiction |].
      exact G.
Qed.

Theorem connected_edges (E : list (V * V)) (Vs : list V) :
  NoDup Vs -> (forall e, In e E -> In (fst e) Vs /\ In (snd e) Vs) ->
  gconnected Vs E -> length Vs <= S (length E).
Proof. apply (connected_edges_n (length E)); reflexivity. Qed.

(** ** 到達可能性の決定手続き

    辺 (a,b) を先頭に足したグラフで p から q へ行けるのは、
    元のグラフで行けるか、a か b を経由して行けるとき。これで辺の数の帰納法により決定できる。 *)

Lemma gconn_cons_iff (a b : V) (E : list (V * V)) (p q : V) :
  gconn ((a, b) :: E) p q <->
  gconn E p q \/ (gconn E p a /\ gconn E b q) \/ (gconn E p b /\ gconn E a q).
Proof.
split.
- induction 1 as [p | p q r H G IH]; [left; constructor |].
  destruct H as [[E1 | H] | [E1 | H]].
  + injection E1 as <- <-.
    destruct IH as [I | [[I1 I2] | [I1 I2]]].
    * right; left; split; [constructor | exact I].
    * left; exact (gconn_trans _ _ _ _ (gconn_sym _ _ _ I1) I2).
    * left; exact I2.
  + assert (S : gconn E p q) by (apply (g_step _ _ q); [left; exact H | constructor]).
    destruct IH as [I | [[I1 I2] | [I1 I2]]].
    * left; exact (gconn_trans _ _ _ _ S I).
    * right; left; split; [exact (gconn_trans _ _ _ _ S I1) | exact I2].
    * right; right; split; [exact (gconn_trans _ _ _ _ S I1) | exact I2].
  + injection E1 as <- <-.
    destruct IH as [I | [[I1 I2] | [I1 I2]]].
    * right; right; split; [constructor | exact I].
    * left; exact I2.
    * left; exact (gconn_trans _ _ _ _ (gconn_sym _ _ _ I1) I2).
  + assert (S : gconn E p q) by (apply (g_step _ _ q); [right; exact H | constructor]).
    destruct IH as [I | [[I1 I2] | [I1 I2]]].
    * left; exact (gconn_trans _ _ _ _ S I).
    * right; left; split; [exact (gconn_trans _ _ _ _ S I1) | exact I2].
    * right; right; split; [exact (gconn_trans _ _ _ _ S I1) | exact I2].
- assert (M : forall x y, gconn E x y -> gconn ((a, b) :: E) x y)
    by (apply gconn_mono; intros; now right).
  assert (Eab : gconn ((a, b) :: E) a b) by (apply (g_step _ _ b); [left; now left | constructor]).
  intros [I | [[I1 I2] | [I1 I2]]].
  + exact (M _ _ I).
  + exact (gconn_trans _ _ _ _ (gconn_trans _ _ _ _ (M _ _ I1) Eab) (M _ _ I2)).
  + exact (gconn_trans _ _ _ _ (gconn_trans _ _ _ _ (M _ _ I1) (gconn_sym _ _ _ Eab)) (M _ _ I2)).
Qed.

Lemma gconn_nil (p q : V) : gconn [] p q -> p = q.
Proof. intro G; inversion G as [| p' q' r' H]; [reflexivity | destruct H as [[] | []]]. Qed.

Theorem gconn_dec (E : list (V * V)) : forall p q, {gconn E p q} + {~ gconn E p q}.
Proof.
induction E as [| [a b] E IH]; intros p q.
- destruct (V_dec p q) as [<- | N]; [left; constructor | right; intro G; apply N, gconn_nil, G].
- destruct (IH p q) as [Y | N1]; [left; apply gconn_cons_iff; now left |].
  destruct (IH p a) as [Y1 | N2]; [destruct (IH b q) as [Y2 | N3] |].
  + left; apply gconn_cons_iff; right; left; tauto.
  + destruct (IH p b) as [Y3 | N4]; [destruct (IH a q) as [Y4 | N5] |].
    * left; apply gconn_cons_iff; right; right; tauto.
    * right; intro G; apply gconn_cons_iff in G; tauto.
    * right; intro G; apply gconn_cons_iff in G; tauto.
  + destruct (IH p b) as [Y3 | N4]; [destruct (IH a q) as [Y4 | N5] |].
    * left; apply gconn_cons_iff; right; right; tauto.
    * right; intro G; apply gconn_cons_iff in G; tauto.
    * right; intro G; apply gconn_cons_iff in G; tauto.
Defined.

End GraphV.

Arguments gconn {V} E _ _.
Arguments gconnected {V} Vs E.
