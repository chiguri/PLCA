(** Coq 8.4 の算術補題名のうち Rocq 9 で削除されたものを、8.4 と同じ型で再定義する。
    移植を機械的に保つための互換層。証明はすべて lia による。 *)
From Stdlib Require Import Arith Lia.

Lemma plus_comm : forall n m : nat, n + m = m + n.
Proof. intros; lia. Qed.

Lemma plus_assoc : forall n m p : nat, n + (m + p) = n + m + p.
Proof. intros; lia. Qed.

Lemma plus_reg_l : forall n m p : nat, p + n = p + m -> n = m.
Proof. intros; lia. Qed.

Lemma le_Sn_le : forall n m : nat, S n <= m -> n <= m.
Proof. intros; lia. Qed.

Lemma neq_0_lt : forall n : nat, 0 <> n -> 0 < n.
Proof. intros; lia. Qed.

Lemma lt_S_n : forall n m : nat, S n < S m -> n < m.
Proof. intros; lia. Qed.

Lemma le_plus_r : forall n m : nat, m <= n + m.
Proof. intros; lia. Qed.

Lemma le_lt_or_eq : forall n m : nat, n <= m -> n < m \/ n = m.
Proof. intros; lia. Qed.

Lemma le_trans : forall n m p : nat, n <= m -> m <= p -> n <= p.
Proof. intros; lia. Qed.

(** 8.4 では Omega が推移的に読み込まれていたファイルがあるため、Lia を再エクスポートする。 *)
From Stdlib Require Export Lia.
