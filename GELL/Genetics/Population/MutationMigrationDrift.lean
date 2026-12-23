module

public import Mathlib.Analysis.SpecificLimits.Basic
public import GELL.Genetics.Population.GeneDiversity

@[expose] public section

/-!
# Mutation, migration and drift

What changes allele frequencies when alleles do not differ in fitness, at a locus with any number
of alleles.

**Migration.** Each generation, a share `m` of the gametes come from a source
(`migrate`). Allele frequencies approach those of the source at the rate `1 - m`
(`migration_freq_sub`, `tendsto_migration`; Wright 1931). In a population of demes that send
migrants to a common pool, the demes come closer to each other at the same rate, the mean allele
frequencies do not move (`pool_islandModel`), and the gene diversity between demes is multiplied
by `(1 - m)²` (`geneDiversityBetweenWeighted_islandModel`).

**Mutation.** An allele becomes another by a distribution that depends on it (`mutate`). When the
new allele does not depend on the old one, mutation is migration from a source
(`mutate_eq_migrate`). With two alleles that mutate into each other at the rates `u` and `v`, the
frequency of the first approaches `v / (u + v)` at the rate `1 - u - v`
(`BiallelicLocus.mutation_freq_sub`, `BiallelicLocus.tendsto_mutation`; Wright 1931).

**Drift.** The next generation descends from `n` gametes drawn from the pool, twice the number of
individuals in a diploid population (Fisher 1930; Wright 1931). The expected frequency of an
allele does not change (`expect_sampleFreq`), and the expected gene diversity is multiplied by
`1 - 1/n` at every generation (`expect_expectedHeterozygosity_sampleFreq`,
`driftOperator_iterate_expectedHeterozygosity`).

## References

* Fisher, R. A. (1930). *The Genetical Theory of Natural Selection*. Clarendon Press.
* Wright, S. (1931). Evolution in Mendelian populations. *Genetics* 16, 97–159.
-/

open Filter Topology

variable {l : Locus}

/-! ## Migration -/

/-- Allele frequencies after a generation in which a share `m` of the gametes come from a source
    with allele frequencies `q`. -/
noncomputable def migrate (m : unitInterval) (q p : AlleleFreq l) : AlleleFreq l :=
  FreqDist.mix m p q

/-- **Migration** brings allele frequencies closer to those of the source: after `t` generations,
    their distance is `(1 - m)^t` times what it was. -/
theorem migration_freq_sub (m : unitInterval) (q p : AlleleFreq l) (t : ℕ) (a : Allele l) :
    ((migrate m q)^[t] p).freq a - q.freq a = (1 - m) ^ t * (p.freq a - q.freq a) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h : ((migrate m q)^[t + 1] p).freq a =
        (1 - m) * ((migrate m q)^[t] p).freq a + m * q.freq a := by
      rw [Function.iterate_succ_apply']
      rfl
    rw [h, show ∀ x : ℝ, (1 - (m : ℝ)) * x + m * q.freq a - q.freq a = (1 - m) * (x - q.freq a) by
      intros; ring, ih]
    ring

/-- With any migration, allele frequencies approach those of the source. -/
theorem tendsto_migration {m : unitInterval} (hm : 0 < (m : ℝ)) (q p : AlleleFreq l)
    (a : Allele l) :
    Tendsto (fun t => ((migrate m q)^[t] p).freq a) atTop (𝓝 (q.freq a)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  simp only [migration_freq_sub]
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (unitInterval.le_one m))
    (by linarith : (1 : ℝ) - m < 1)
  simpa using h.mul_const (p.freq a - q.freq a)

section Islands

variable {κ : Type*} [Fintype κ]

/-- One generation of migration among demes that contribute to a common pool by the weights `w`,
    from which a share `m` of the gametes of each deme are drawn. -/
noncomputable def islandModel (m : unitInterval) (w : FreqDist κ) (P : κ → AlleleFreq l) :
    κ → AlleleFreq l :=
  fun k => migrate m (AlleleFreq.poolWeighted w P) (P k)

/-- Migration among demes does not change the allele frequencies of the whole population. -/
theorem pool_islandModel (m : unitInterval) (w : FreqDist κ) (P : κ → AlleleFreq l) :
    AlleleFreq.poolWeighted w (islandModel m w P) = AlleleFreq.poolWeighted w P := by
  refine FreqDist.ext_expect fun v => ?_
  simp only [AlleleFreq.poolWeighted, islandModel, migrate, FreqDist.expect_pool,
    FreqDist.expect_mix, FreqDist.expect_add, FreqDist.expect_const_mul, FreqDist.expect_const]
  ring

/-- **Migration brings demes together.** Each generation multiplies the gene diversity between
    demes by `(1 - m)²`. -/
theorem geneDiversityBetweenWeighted_islandModel (m : unitInterval) (w : FreqDist κ)
    (P : κ → AlleleFreq l) :
    geneDiversityBetweenWeighted w (islandModel m w P) =
      (1 - m) ^ 2 * geneDiversityBetweenWeighted w P := by
  simp only [geneDiversityBetweenWeighted, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hmean : (w.expect fun k => (islandModel m w P k).freq a) = w.expect fun k => (P k).freq a :=
    congrArg (fun p : AlleleFreq l => p.prob a) (pool_islandModel m w P)
  rw [FreqDist.var, hmean, FreqDist.var, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : (islandModel m w P k).freq a - (w.expect fun k => (P k).freq a) =
      (1 - m) * ((P k).freq a - w.expect fun k => (P k).freq a) := by
    change (1 - (m : ℝ)) * (P k).prob a + m * (w.expect fun k => (P k).prob a) - _ = _
    ring
  rw [h]
  ring

end Islands

/-! ## Mutation -/

/-- Allele frequencies after mutation: a gamete that carries `a` carries, after mutation, an
    allele drawn from `μ a`. -/
def mutate (μ : Allele l → AlleleFreq l) (p : AlleleFreq l) : AlleleFreq l := FreqDist.pool p μ

/-- When a mutant allele is drawn from the same distribution `q` whatever the allele it replaces,
    mutation at the rate `m` is migration from a source with the allele frequencies `q`. -/
theorem mutate_eq_migrate (m : unitInterval) (q p : AlleleFreq l) :
    mutate (fun a => FreqDist.mix m (FreqDist.pure a) q) p = migrate m q p := by
  refine FreqDist.ext_expect fun v => ?_
  simp only [mutate, migrate, FreqDist.expect_pool, FreqDist.expect_mix, FreqDist.expect_pure,
    FreqDist.expect_add, FreqDist.expect_const_mul, FreqDist.expect_const]

namespace BiallelicLocus

variable (b : BiallelicLocus)

/-- Mutation between two alleles: the first becomes the second at the rate `u`, and the second the
    first at the rate `v`. -/
noncomputable def mutation (u v : unitInterval) (a : Allele b.locus) : AlleleFreq b.locus :=
  if a = b.allele₁ then FreqDist.mix u (FreqDist.pure b.allele₁) (FreqDist.pure b.allele₂)
  else FreqDist.mix v (FreqDist.pure b.allele₂) (FreqDist.pure b.allele₁)

/-- The frequency of the first allele after mutation: `(1 - u) p + v q`. -/
theorem mutate_freq (u v : unitInterval) (p : AlleleFreq b.locus) :
    (mutate (b.mutation u v) p).freq b.allele₁ =
      (1 - u) * p.freq b.allele₁ + v * p.freq b.allele₂ := by
  have h₂ : b.allele₂ ≠ b.allele₁ := b.ne.symm
  simp only [mutate, FreqDist.pool, AlleleFreq.freq, FreqDist.expect, b.sum_alleles, mutation,
    ite_true, ite_eq_right h₂, FreqDist.mix_prob, FreqDist.pure, ite_eq_right b.ne]
  ring

/-- **The balance of mutation.** The distance of an allele from its equilibrium frequency
    `v / (u + v)` is multiplied by `1 - u - v` at every generation. -/
theorem mutation_freq_sub {u v : unitInterval} (huv : (u : ℝ) + v ≠ 0) (p : AlleleFreq b.locus)
    (t : ℕ) :
    ((mutate (b.mutation u v))^[t] p).freq b.allele₁ - v / (u + v) =
      (1 - u - v) ^ t * (p.freq b.allele₁ - v / (u + v)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hq := b.freq_add_eq_one ((mutate (b.mutation u v))^[t] p)
    rw [Function.iterate_succ_apply', b.mutate_freq,
      show ((mutate (b.mutation u v))^[t] p).freq b.allele₂ =
        1 - ((mutate (b.mutation u v))^[t] p).freq b.allele₁ by linarith,
      show ∀ x : ℝ, (1 - (u : ℝ)) * x + v * (1 - x) - v / (u + v) =
        (1 - u - v) * (x - v / (u + v)) by intro x; field_simp; ring, ih]
    ring

/-- Allele frequencies approach the balance `v / (u + v)` when alleles mutate, unless all of them
    do at every generation. -/
theorem tendsto_mutation {u v : unitInterval} (h0 : 0 < (u : ℝ) + v) (h2 : (u : ℝ) + v < 2)
    (p : AlleleFreq b.locus) :
    Tendsto (fun t => ((mutate (b.mutation u v))^[t] p).freq b.allele₁) atTop
      (𝓝 (v / (u + v))) := by
  rw [← tendsto_sub_nhds_zero_iff]
  simp only [b.mutation_freq_sub h0.ne']
  have h : |1 - (u : ℝ) - v| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h).mul_const
    (p.freq b.allele₁ - v / (u + v))

end BiallelicLocus

/-! ## Drift -/

section Drift

variable {κ : Type*} [Fintype κ]

/-- The allele frequencies among the sampled gametes `x`. -/
noncomputable def sampleFreq [Nonempty κ] (x : κ → Allele l) : AlleleFreq l :=
  (FreqDist.uniform κ).map x

/-- The frequency of an allele in a sample: the share of the gametes that carry it. -/
theorem sampleFreq_freq [Nonempty κ] (x : κ → Allele l) (a : Allele l) :
    (sampleFreq x).freq a = (∑ k, if x k = a then 1 else 0) / Fintype.card κ := by
  have h := FreqDist.expect_map (FreqDist.uniform κ) x fun b => if b = a then 1 else 0
  rw [FreqDist.expect_ite_eq, FreqDist.expect_uniform, 𝔼_eq_sum] at h
  exact h

variable [DecidableEq κ]

/-- The gametes of the next generation, drawn independently from the pool. -/
def sampledGametes (κ : Type*) [Fintype κ] [DecidableEq κ] (p : AlleleFreq l) :
    FreqDist (κ → Allele l) :=
  FreqDist.pi fun _ => p

/-- **Drift has no direction**: the expected frequency of an allele in a sample is its frequency in
    the pool. -/
theorem expect_sampleFreq [Nonempty κ] (p : AlleleFreq l) (a : Allele l) :
    ((sampledGametes κ p).expect fun x => (sampleFreq x).freq a) = p.freq a := by
  have hn : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [sampleFreq_freq, FreqDist.expect_div_const, FreqDist.expect_finsetSum, sampledGametes]
  rw [Finset.sum_congr rfl fun k _ =>
      FreqDist.expect_pi_apply (fun _ : κ => p) k fun b => if b = a then 1 else 0]
  simp only [FreqDist.expect_ite_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ hn]

/-- The expected square of the frequency of an allele in a sample of `n` gametes:
    `p² + p(1 - p)/n`. -/
theorem expect_sampleFreq_sq [Nonempty κ] (p : AlleleFreq l) (a : Allele l) :
    ((sampledGametes κ p).expect fun x => (sampleFreq x).freq a ^ 2) =
      p.freq a ^ 2 + p.freq a * (1 - p.freq a) / Fintype.card κ := by
  have hn : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- A pair of draws carries the allele twice with probability `p²`, and a draw paired with itself
  -- with probability `p`.
  have hpair : ∀ j k : κ, ((sampledGametes κ p).expect fun x =>
      (if x j = a then (1 : ℝ) else 0) * if x k = a then 1 else 0) =
        p.prob a ^ 2 + if j = k then p.prob a * (1 - p.prob a) else 0 := fun j k => by
    by_cases hjk : j = k
    · subst hjk
      have h1 : (fun x : κ → Allele l => (if x j = a then (1 : ℝ) else 0) *
          if x j = a then 1 else 0) = fun x => if x j = a then 1 else 0 := by
        funext x
        split_ifs <;> simp
      rw [h1, sampledGametes,
        FreqDist.expect_pi_apply (fun _ : κ => p) j fun b => if b = a then 1 else 0,
        FreqDist.expect_ite_eq]
      simp only [ite_true]
      ring
    · rw [sampledGametes, FreqDist.expect_pi_mul (fun _ : κ => p) hjk
        (fun b => if b = a then 1 else 0) fun b => if b = a then 1 else 0,
        FreqDist.expect_ite_eq, ite_eq_right hjk]
      ring
  have hsq : ∀ x : κ → Allele l, (sampleFreq x).freq a ^ 2 =
      (∑ j, ∑ k, (if x j = a then (1 : ℝ) else 0) * if x k = a then 1 else 0) /
        (Fintype.card κ : ℝ) ^ 2 := fun x => by
    rw [sampleFreq_freq, div_pow, sq (∑ k, _), Finset.sum_mul_sum]
  simp only [hsq, FreqDist.expect_div_const, FreqDist.expect_finsetSum, hpair,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  simp only [AlleleFreq.freq]
  field_simp

/-- **Drift erodes gene diversity.** The expected gene diversity among `n` gametes drawn from the
    pool is `1 - 1/n` times that of the pool (Wright 1931). -/
theorem expect_expectedHeterozygosity_sampleFreq [Nonempty κ] (p : AlleleFreq l) :
    ((sampledGametes κ p).expect fun x => expectedHeterozygosity (sampleFreq x)) =
      (1 - 1 / Fintype.card κ) * expectedHeterozygosity p := by
  have h1 : ∑ a, p.freq a = 1 := p.total
  simp only [expectedHeterozygosity, FreqDist.expect_sub, FreqDist.expect_const,
    FreqDist.expect_finsetSum, expect_sampleFreq_sq, Finset.sum_add_distrib, ← Finset.sum_div,
    mul_sub, mul_one, Finset.sum_sub_distrib, h1, ← sq]
  ring

/-- The expected value, one generation later, of a quantity `F` that depends on allele
    frequencies, when the next generation descends from as many gametes as `κ` has members. -/
noncomputable def driftOperator (κ : Type*) [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (F : AlleleFreq l → ℝ) : AlleleFreq l → ℝ :=
  fun p => (sampledGametes κ p).expect fun x => F (sampleFreq x)

/-- After `t` generations of drift, the expected gene diversity is `(1 - 1/n)^t` times what it
    was. -/
theorem driftOperator_iterate_expectedHeterozygosity [Nonempty κ] (t : ℕ) (p : AlleleFreq l) :
    (driftOperator κ)^[t] expectedHeterozygosity p =
      (1 - 1 / Fintype.card κ) ^ t * expectedHeterozygosity p := by
  induction t generalizing p with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', driftOperator]
    simp only [ih, FreqDist.expect_const_mul, expect_expectedHeterozygosity_sampleFreq]
    ring

end Drift
