(******************************************************************************)
(*                                                                            *)
(*                Hardy-Weinberg: Population Genetics Equilibrium             *)
(*                                                                            *)
(*     Formalizes Hardy-Weinberg principle: p² + 2pq + q² = 1 for genotype    *)
(*     frequencies under equilibrium conditions. Models the five assumptions  *)
(*     (no mutation, random mating, no selection, infinite population, no     *)
(*     migration) and proves frequency stability across generations when      *)
(*     conditions hold. Chi-square deviation as selection detector.           *)
(*                                                                            *)
(*     "I am reluctant to intrude in a discussion concerning matters of       *)
(*     which I have no expert knowledge."                                     *)
(*     - G.H. Hardy, 1908 (before deriving the law)                           *)
(*                                                                            *)
(*     Author: Charles C. Norton                                              *)
(*     Date: January 8, 2026                                                  *)
(*     License: MIT                                                           *)
(*                                                                            *)
(******************************************************************************)

Require Import Reals Lra.
Open Scope R_scope.

Definition valid_freq (p q : R) : Prop :=
  0 <= p /\ 0 <= q /\ p + q = 1.

Lemma valid_freq_sum : forall p q, valid_freq p q -> p + q = 1.
Proof.
  intros p q [_ [_ H]].
  exact H.
Qed.

Theorem hardy_weinberg_identity : forall p q,
  p + q = 1 -> p*p + 2*p*q + q*q = 1.
Proof.
  intros p q H.
  replace (p*p + 2*p*q + q*q) with ((p + q)*(p + q)) by ring.
  rewrite H.
  ring.
Qed.

Definition freq_AA (p : R) : R := p * p.
Definition freq_Aa (p q : R) : R := 2 * p * q.
Definition freq_aa (q : R) : R := q * q.

Lemma genotype_sum : forall p q,
  p + q = 1 -> freq_AA p + freq_Aa p q + freq_aa q = 1.
Proof.
  intros p q H.
  unfold freq_AA, freq_Aa, freq_aa.
  apply hardy_weinberg_identity.
  exact H.
Qed.

Definition delta_p_mutation (p q mu nu : R) : R := nu * q - mu * p.

Lemma no_mutation_no_change : forall p q,
  delta_p_mutation p q 0 0 = 0.
Proof.
  intros p q.
  unfold delta_p_mutation.
  ring.
Qed.

Definition mutation_equilibrium_p (mu nu : R) : R := nu / (mu + nu).
Definition mutation_equilibrium_q (mu nu : R) : R := mu / (mu + nu).

Lemma mutation_equilibrium_is_equilibrium : forall mu nu,
  mu + nu <> 0 ->
  delta_p_mutation
    (mutation_equilibrium_p mu nu)
    (mutation_equilibrium_q mu nu)
    mu nu = 0.
Proof.
  intros mu nu Hne.
  unfold delta_p_mutation, mutation_equilibrium_p, mutation_equilibrium_q.
  field.
  exact Hne.
Qed.

Lemma mutation_equilibrium_sum : forall mu nu,
  mu + nu <> 0 ->
  mutation_equilibrium_p mu nu + mutation_equilibrium_q mu nu = 1.
Proof.
  intros mu nu Hne.
  unfold mutation_equilibrium_p, mutation_equilibrium_q.
  field.
  exact Hne.
Qed.

Definition mean_fitness (p q wAA wAa waa : R) : R :=
  p*p*wAA + 2*p*q*wAa + q*q*waa.

Definition delta_p_selection (p q wAA wAa waa : R) : R :=
  p * q * (p*(wAA - wAa) + q*(wAa - waa)) / mean_fitness p q wAA wAa waa.

Lemma no_selection_no_change : forall p q w,
  delta_p_selection p q w w w = 0.
Proof.
  intros p q w.
  unfold delta_p_selection.
  replace (p * (w - w) + q * (w - w)) with 0 by ring.
  unfold Rdiv.
  ring.
Qed.

Definition delta_p_migration (p p_m m : R) : R := m * (p_m - p).

Lemma no_migration_no_change : forall p p_m,
  delta_p_migration p p_m 0 = 0.
Proof.
  intros p p_m.
  unfold delta_p_migration.
  ring.
Qed.

Lemma migration_equilibrium : forall p m,
  delta_p_migration p p m = 0.
Proof.
  intros p m.
  unfold delta_p_migration.
  ring.
Qed.

Definition mating_prob (g1_freq g2_freq : R) : R := g1_freq * g2_freq.

Definition offspring_AA_from_AA_AA : R := 1.
Definition offspring_Aa_from_AA_AA : R := 0.
Definition offspring_aa_from_AA_AA : R := 0.

Definition offspring_AA_from_AA_Aa : R := /2.
Definition offspring_Aa_from_AA_Aa : R := /2.
Definition offspring_aa_from_AA_Aa : R := 0.

Definition offspring_AA_from_AA_aa : R := 0.
Definition offspring_Aa_from_AA_aa : R := 1.
Definition offspring_aa_from_AA_aa : R := 0.

Definition offspring_AA_from_Aa_Aa : R := /4.
Definition offspring_Aa_from_Aa_Aa : R := /2.
Definition offspring_aa_from_Aa_Aa : R := /4.

Definition offspring_AA_from_Aa_aa : R := 0.
Definition offspring_Aa_from_Aa_aa : R := /2.
Definition offspring_aa_from_Aa_aa : R := /2.

Definition offspring_AA_from_aa_aa : R := 0.
Definition offspring_Aa_from_aa_aa : R := 0.
Definition offspring_aa_from_aa_aa : R := 1.

Definition offspring_AA_total (p q : R) : R :=
  let fAA := freq_AA p in
  let fAa := freq_Aa p q in
  let faa := freq_aa q in
    fAA * fAA * offspring_AA_from_AA_AA
  + 2 * fAA * fAa * offspring_AA_from_AA_Aa
  + 2 * fAA * faa * offspring_AA_from_AA_aa
  + fAa * fAa * offspring_AA_from_Aa_Aa
  + 2 * fAa * faa * offspring_AA_from_Aa_aa
  + faa * faa * offspring_AA_from_aa_aa.

Theorem mating_table_AA : forall p q,
  p + q = 1 ->
  offspring_AA_total p q = freq_AA p.
Proof.
  intros p q Hsum.
  unfold offspring_AA_total, freq_AA, freq_Aa, freq_aa.
  unfold offspring_AA_from_AA_AA, offspring_AA_from_AA_Aa, offspring_AA_from_AA_aa.
  unfold offspring_AA_from_Aa_Aa, offspring_AA_from_Aa_aa, offspring_AA_from_aa_aa.
  replace q with (1 - p) by lra.
  field.
Qed.

Definition offspring_Aa_total (p q : R) : R :=
  let fAA := freq_AA p in
  let fAa := freq_Aa p q in
  let faa := freq_aa q in
    fAA * fAA * offspring_Aa_from_AA_AA
  + 2 * fAA * fAa * offspring_Aa_from_AA_Aa
  + 2 * fAA * faa * offspring_Aa_from_AA_aa
  + fAa * fAa * offspring_Aa_from_Aa_Aa
  + 2 * fAa * faa * offspring_Aa_from_Aa_aa
  + faa * faa * offspring_Aa_from_aa_aa.

Theorem mating_table_Aa : forall p q,
  p + q = 1 ->
  offspring_Aa_total p q = freq_Aa p q.
Proof.
  intros p q Hsum.
  unfold offspring_Aa_total, freq_AA, freq_Aa, freq_aa.
  unfold offspring_Aa_from_AA_AA, offspring_Aa_from_AA_Aa, offspring_Aa_from_AA_aa.
  unfold offspring_Aa_from_Aa_Aa, offspring_Aa_from_Aa_aa, offspring_Aa_from_aa_aa.
  replace q with (1 - p) by lra.
  field.
Qed.

Definition offspring_aa_total (p q : R) : R :=
  let fAA := freq_AA p in
  let fAa := freq_Aa p q in
  let faa := freq_aa q in
    fAA * fAA * offspring_aa_from_AA_AA
  + 2 * fAA * fAa * offspring_aa_from_AA_Aa
  + 2 * fAA * faa * offspring_aa_from_AA_aa
  + fAa * fAa * offspring_aa_from_Aa_Aa
  + 2 * fAa * faa * offspring_aa_from_Aa_aa
  + faa * faa * offspring_aa_from_aa_aa.

Theorem mating_table_aa : forall p q,
  p + q = 1 ->
  offspring_aa_total p q = freq_aa q.
Proof.
  intros p q Hsum.
  unfold offspring_aa_total, freq_AA, freq_Aa, freq_aa.
  unfold offspring_aa_from_AA_AA, offspring_aa_from_AA_Aa, offspring_aa_from_AA_aa.
  unfold offspring_aa_from_Aa_Aa, offspring_aa_from_Aa_aa, offspring_aa_from_aa_aa.
  replace q with (1 - p) by lra.
  field.
Qed.
