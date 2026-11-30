(** * PLCA の同値性（論文 Lemma 4.2 の形）

    X ≈' Y：Point は並べ替え、Line は向きと並べ替え、Circuit は回転と並べ替え、
    Area は（各 Area の中の Circuit の回転と並べ替えを含めて）並べ替え、outermost は回転を除いて一致。

    `listR R K K'`：K' を並べ替えると、K と各要素が R で対応する。 *)

From Stdlib Require Import List Permutation Lia.
From PLCA Require Import EqIn Rotate PLCAobject.
Import ListNotations.

Definition listR {X Y : Type} (R : X -> Y -> Prop) (K : list X) (K' : list Y) : Prop :=
  exists K'', Permutation K' K'' /\ Forall2 R K K''.

Definition PLCAeq2 (P : list Point) (L : list Line) (C : list Circuit) (A : list Area) (o : Circuit)
                   (P' : list Point) (L' : list Line) (C' : list Circuit) (A' : list Area) (o' : Circuit) : Prop :=
  Permutation P P' /\ listR eq_ul L L' /\ listR Rot C C' /\ listR (listR Rot) A A' /\ Rot o o'.

(** ** listR の基本 *)

Section ListR.

Context {X Y : Type} (R : X -> Y -> Prop).

Lemma listR_nil : listR R [] [].
Proof. exists []; split; constructor. Qed.

Lemma listR_cons (x : X) (y : Y) (K : list X) (K' : list Y) : R x y -> listR R K K' -> listR R (x :: K) (y :: K').
Proof. intros H [K'' [Pm F]]; exists (y :: K''); split; [constructor; exact Pm | constructor; assumption]. Qed.

Lemma listR_perm_r (K : list X) (K' K2 : list Y) : listR R K K' -> Permutation K' K2 -> listR R K K2.
Proof. intros [K'' [Pm F]] P2; exists K''; split; [eapply Permutation_trans; [apply Permutation_sym, P2 | exact Pm] | exact F]. Qed.

Lemma Forall2_perm_l (K K1 : list X) (K' : list Y) :
  Forall2 R K K' -> Permutation K K1 -> exists K1', Permutation K' K1' /\ Forall2 R K1 K1'.
Proof.
intros F Pm; revert K' F; induction Pm as [| x K K1 Pm IH | x x' K | K K1 K2 P1 IH1 P2 IH2]; intros K' F.
- inversion F; subst; exists []; split; constructor.
- inversion F as [| ? y ? K'0 Hxy F']; subst.
  destruct (IH K'0 F') as [K1' [P' F1]]; exists (y :: K1'); split; [constructor; exact P' | constructor; assumption].
- inversion F as [| ? y ? K'0 Hxy F']; subst; inversion F' as [| ? y' ? K'1 Hxy' F'']; subst.
  exists (y' :: y :: K'1); split; [constructor | repeat constructor; assumption].
- destruct (IH1 K' F) as [K1' [P' F1]]; destruct (IH2 K1' F1) as [K2' [P'' F2]].
  exists K2'; split; [eapply Permutation_trans; eassumption | exact F2].
Qed.

Lemma listR_perm_l (K K1 : list X) (K' : list Y) : listR R K K' -> Permutation K K1 -> listR R K1 K'.
Proof.
intros [K'' [Pm F]] P1; destruct (Forall2_perm_l K K1 K'' F P1) as [K1' [P' F1]].
exists K1'; split; [eapply Permutation_trans; eassumption | exact F1].
Qed.

Lemma listR_app (K1 K2 : list X) (K1' K2' : list Y) : listR R K1 K1' -> listR R K2 K2' -> listR R (K1 ++ K2) (K1' ++ K2').
Proof.
intros [M1 [P1 F1]] [M2 [P2 F2]]; exists (M1 ++ M2); split; [apply Permutation_app; assumption | apply Forall2_app; assumption].
Qed.

Lemma listR_length (K : list X) (K' : list Y) : listR R K K' -> length K = length K'.
Proof. intros [M [Pm F]]; rewrite (Permutation_length Pm); exact (Forall2_length F). Qed.

(** 対応する要素を 1 つずつ取り除く *)
Lemma listR_in (K : list X) (K' : list Y) (x : X) :
  listR R K K' -> In x K -> exists y K1 K1', In y K' /\ R x y /\ Permutation K (x :: K1) /\ Permutation K' (y :: K1') /\ listR R K1 K1'.
Proof.
intros [M [Pm F]] Hx; destruct (in_split _ _ Hx) as [A [B E]]; subst K.
apply Forall2_app_inv_l in F; destruct F as [MA [MB [FA [FB EM]]]].
inversion FB as [| ? y ? MB' Hxy FB']; subst.
exists y, (A ++ B), (MA ++ MB'); repeat split.
- apply (Permutation_in _ (Permutation_sym Pm)), in_or_app; right; now left.
- exact Hxy.
- apply Permutation_sym, Permutation_middle.
- eapply Permutation_trans; [exact Pm | apply Permutation_sym, Permutation_middle].
- exists (MA ++ MB'); split; [reflexivity | apply Forall2_app; assumption].
Qed.

End ListR.
