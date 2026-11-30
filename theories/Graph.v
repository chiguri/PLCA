(** * 有限グラフの基本補題：連結なら 辺の数 ≥ 点の数 − 1

    点は nat、辺は点の組（向きは無視、多重辺・自己ループも許す）。
    PLCA の Line のグラフと、成分と Area を Circuit で結んだグラフの両方に使う。 *)

From Stdlib Require Import List Arith Lia.
Import ListNotations.

Section Graph.

Variable E : list (nat * nat).

(** 辺をたどって p から q へ行ける *)
Inductive gconn : nat -> nat -> Prop :=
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

Definition gconnected (V : list nat) (E : list (nat * nat)) : Prop :=
  forall p q, In p V -> In q V -> gconn E p q.

Lemma gconn_mono (E E' : list (nat * nat)) :
  (forall e, In e E -> In e E') -> forall p q, gconn E p q -> gconn E' p q.
Proof. intros H p q G; induction G; [constructor | eapply g_step; [| eauto]; firstorder]. Qed.

(** 辺 (a,b) を縮約する：b を a に付け替える *)
Definition ren (a b x : nat) : nat := if Nat.eqb x b then a else x.
Definition ren_e (a b : nat) (e : nat * nat) : nat * nat := (ren a b (fst e), ren a b (snd e)).

Lemma gconn_contract (a b : nat) (E : list (nat * nat)) (p q : nat) :
  gconn ((a, b) :: E) p q -> gconn (map (ren_e a b) E) (ren a b p) (ren a b q).
Proof.
induction 1 as [p | p q r H G IH]; [constructor |].
destruct H as [[E1 | H] | [E1 | H]].
- injection E1 as <- <-. unfold ren in *. rewrite Nat.eqb_refl in IH.
  destruct (Nat.eqb a b) eqn:Eab; [exact IH | exact IH].
- apply (g_step _ _ (ren a b q)); [left; apply (in_map (ren_e a b) _ _ H) | exact IH].
- injection E1 as <- <-. unfold ren in *. rewrite Nat.eqb_refl in *.
  destruct (Nat.eqb a b) eqn:Eab; [exact IH | exact IH].
- apply (g_step _ _ (ren a b q)); [right; apply (in_map (ren_e a b) _ _ H) | exact IH].
Qed.

Lemma remove_length_NoDup (b : nat) (V : list nat) :
  NoDup V -> In b V -> S (length (remove Nat.eq_dec b V)) = length V.
Proof.
intros Hnd Hb; induction Hnd as [| x V Hx Hnd IH]; [contradiction |].
simpl; destruct (Nat.eq_dec b x) as [-> | N].
- rewrite notin_remove; auto.
- simpl; destruct Hb as [E | Hb]; [congruence | rewrite (IH Hb); reflexivity].
Qed.

Lemma NoDup_remove' (b : nat) (V : list nat) : NoDup V -> NoDup (remove Nat.eq_dec b V).
Proof.
induction 1 as [| x V Hx Hnd IH]; simpl; [constructor |].
destruct (Nat.eq_dec b x); [exact IH | constructor; [| exact IH]].
intro H; apply Hx; exact (proj1 (in_remove _ _ _ _ H)).
Qed.

Theorem connected_edges_n (n : nat) :
  forall E V, length E = n -> NoDup V ->
  (forall e, In e E -> In (fst e) V /\ In (snd e) V) ->
  gconnected V E -> length V <= S (length E).
Proof.
induction n as [| n IHn]; intros E V Hlen Hnd HE Hc;
  (destruct E as [| [a b] E]; simpl in Hlen; try discriminate).
- (* 辺がなければ点は高々 1 つ *)
  destruct V as [| p [| q V]]; simpl; try lia.
  assert (G := Hc p q ltac:(simpl; tauto) ltac:(simpl; tauto)).
  inversion G as [| p' q' r' H]; subst.
  + inversion Hnd; subst; exfalso; simpl in *; tauto.
  + destruct H as [[] | []].
- simpl.
  destruct (HE (a, b) ltac:(left; reflexivity)) as [Ha Hb]; simpl in Ha, Hb.
  destruct (Nat.eq_dec a b) as [<- | Nab].
  + (* 自己ループは取り除くだけ *)
    assert (length V <= S (length E)); [| lia].
    apply (IHn E); auto.
    * intros e He; apply HE; right; exact He.
    * intros p q Hp Hq. assert (G := Hc p q Hp Hq). clear - G.
      induction G as [p | p q r H G IH]; [constructor |].
      destruct H as [[E1 | H] | [E1 | H]]; try (injection E1 as <- <-; exact IH);
        eapply g_step; eauto.
  + (* b を a に縮約する *)
    set (V' := remove Nat.eq_dec b V).
    assert (HV : S (length V') = length V) by (apply remove_length_NoDup; auto).
    assert (length V' <= S (length (map (ren_e a b) E))); [| rewrite length_map in H; lia].
    apply (IHn (map (ren_e a b) E)); [rewrite length_map; lia | | |].
    * apply NoDup_remove'; exact Hnd.
    * intros e He; apply in_map_iff in He; destruct He as [e0 [<- He0]].
      destruct (HE e0 (or_intror He0)) as [H1 H2].
      unfold ren_e, ren; simpl; split;
        [destruct (Nat.eqb (fst e0) b) eqn:Eq | destruct (Nat.eqb (snd e0) b) eqn:Eq];
        try (apply in_in_remove; [intro; subst; contradiction | exact Ha]);
        apply Nat.eqb_neq in Eq; apply in_in_remove; assumption.
    * intros p q Hp Hq.
      apply in_remove in Hp, Hq; destruct Hp as [Hp Np], Hq as [Hq Nq].
      assert (G := gconn_contract a b E p q (Hc p q Hp Hq)).
      unfold ren in G; rewrite (proj2 (Nat.eqb_neq p b) Np), (proj2 (Nat.eqb_neq q b) Nq) in G.
      exact G.
Qed.

Theorem connected_edges (E : list (nat * nat)) (V : list nat) :
  NoDup V -> (forall e, In e E -> In (fst e) V /\ In (snd e) V) ->
  gconnected V E -> length V <= S (length E).
Proof. apply (connected_edges_n (length E)); reflexivity. Qed.
