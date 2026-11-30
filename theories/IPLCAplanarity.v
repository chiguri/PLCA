From PLCA Require Import Compat84.
From Stdlib Require Import List.
From PLCA Require Import PLCAobject InductivePLCA PLCAconsistency PLCAconstraints PLCAembedding PLCAplanar.
From PLCA Require Import IPLCAconsistency IPLCAconnected IPLCAeuler IPLCAvertex.



Lemma IPLCA_satisfies_planarity_condition :
forall(P : list Point)(L : list Line)(C : list Circuit)(A : list Area)(o : Circuit),
 I P L C A o -> PLCAplanarity_condition P L C A o.
intros P L C A o I.
unfold PLCAplanarity_condition.
split.
exact (@InductivePLCAconstraints P L C A o I).
split.
exact (@InductivePLCAconsistency P L C A o I).
split.
exact (IPLCA_vertex P L C A o I).
split.
exact (IPLCA_is_satisfied_PLCAconnected P L C A o I).
exact (IPLCA_is_satisfied_PLCAeuler P L C A o I).
Qed.

(* 目標2 (PLCA_is_planar_statement) が示されれば、帰納的 PLCA は埋め込みを持つ。 *)
Theorem IPLCA_is_planar :
forall(P : list Point)(L : list Line)(C : list Circuit)(A : list Area)(o : Circuit),
 PLCA_is_planar_statement P L C A o ->
 I P L C A o -> PLCAplanar P L C A o.
Proof.
intros P L C A o Hst I.
destruct (IPLCA_satisfies_planarity_condition P L C A o I) as [Hc [Hs [Hv [Hn He]]]].
now apply (Hst Hc Hs Hv Hn).
Qed.
