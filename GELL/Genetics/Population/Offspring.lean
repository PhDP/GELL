module

public import GELL.Genetics.Quantitative.MendelianTransmission

@[expose] public section

/-!
# Offspring genomes

From the fitness of parents to the genomes of their offspring, whatever determines that fitness.
An offspring's genome is one gamete from each parent (Mendel 1866).

**Expected offspring.** When the gametes of the parents, in proportion to their fitness, unite at
random, offspring genotypes are in Hardy–Weinberg proportions at the allele frequencies of the
gamete pool (`offspringGenotypeFreq_eq_hardyWeinberg`), which differ from the parents' by
`Cov[W, p]/W̄` (`gameteFreq_sub_alleleFrequency`).

**Realized broods.** A brood gives each offspring two parents and one gamete from each, whatever
the recombination (`Brood`). The realized change in allele frequency is gene selection on realized
fitness plus the deviation from fair segregation, which captures both meiotic drive and Mendelian
sampling (`alleleFrequency_offspring_sub`).

## References

* Mendel, G. (1866). Versuche über Pflanzen-Hybriden. *Verh. Naturforsch. Ver. Brünn* 4, 3–47.
-/

/-! ## Expected offspring -/

section Offspring

variable {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  {l : Locus}

/-- Frequency of allele `a` among the gametes transmitted by parents with genotypes `g` and fitness
    `W`, under fair segregation: `∑ Wᵢ (doseᵢ / 2) / ∑ Wᵢ`. -/
noncomputable def gameteFreq (W : ι → ℝ) (g : ι → DiploidGenotype l) (a : Allele l) : ℝ :=
  (∑ i, W i * diploidAlleleShare a (g i)) / ∑ i, W i

/-- Expected offspring genotype frequencies when gametes unite at random, each parent contributing
    gametes in proportion to its fitness (Mendel's first law, `mendelianSegregation`). -/
noncomputable def offspringGenotypeFreq (W : ι → ℝ) (g : ι → DiploidGenotype l)
    (γ : DiploidGenotype l) : ℝ :=
  ∑ i, ∑ j, W i / (∑ k, W k) * (W j / ∑ k, W k) * mendelianSegregation (g i) (g j) γ

/-- The parents' genotype distribution, weighted by fitness. -/
noncomputable def fitnessWeightedGenotypes (W : ι → ℝ) (g : ι → DiploidGenotype l)
    (γ : DiploidGenotype l) : ℝ :=
  ∑ i, if g i = γ then W i / ∑ k, W k else 0

omit [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
theorem sum_fitnessWeightedGenotypes_mul (W : ι → ℝ) (g : ι → DiploidGenotype l)
    (F : DiploidGenotype l → ℝ) :
    ∑ γ, fitnessWeightedGenotypes W g γ * F γ = ∑ i, W i / (∑ k, W k) * F (g i) := by
  simp only [fitnessWeightedGenotypes, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

omit [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
theorem offspringGenotypeFreq_eq_randomMatingNext (W : ι → ℝ) (g : ι → DiploidGenotype l)
    (γ : DiploidGenotype l) :
    offspringGenotypeFreq W g γ = randomMatingNext (fitnessWeightedGenotypes W g) γ := by
  unfold offspringGenotypeFreq randomMatingNext
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_fitnessWeightedGenotypes_mul]

omit [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
theorem fitnessWeightedGenotypes_nonneg {W : ι → ℝ} (hW : ∀ i, 0 ≤ W i)
    (g : ι → DiploidGenotype l) (γ : DiploidGenotype l) : 0 ≤ fitnessWeightedGenotypes W g γ :=
  Finset.sum_nonneg fun i _ => by
    split_ifs
    · exact div_nonneg (hW i) (Finset.sum_nonneg fun k _ => hW k)
    · exact le_rfl

omit [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
theorem sum_fitnessWeightedGenotypes {W : ι → ℝ} (hW : ∑ k, W k ≠ 0)
    (g : ι → DiploidGenotype l) : ∑ γ, fitnessWeightedGenotypes W g γ = 1 := by
  have h := sum_fitnessWeightedGenotypes_mul W g (fun _ => 1)
  simp only [mul_one] at h
  rw [h, ← Finset.sum_div, div_self hW]

omit [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
/-- One generation of the life cycle at a locus: when the gametes of the parents, in proportion to
    their fitness, unite at random, offspring genotypes are in Hardy–Weinberg proportions at the
    allele frequencies of the gamete pool. -/
theorem offspringGenotypeFreq_eq_hardyWeinberg {W : ι → ℝ} (hW0 : ∀ i, 0 ≤ W i)
    (hW : ∑ k, W k ≠ 0) (g : ι → DiploidGenotype l) :
    ∃ p : AlleleFreq l, (∀ a, p.freq a = gameteFreq W g a) ∧
      ∀ γ, offspringGenotypeFreq W g γ = hardyWeinberg p γ := by
  refine ⟨alleleFreqOfDist (fitnessWeightedGenotypes W g)
    (fitnessWeightedGenotypes_nonneg hW0 g) (sum_fitnessWeightedGenotypes hW g),
    fun a => ?_, fun γ => ?_⟩
  · simp only [alleleFreqOfDist]
    simp_rw [mul_comm _ (fitnessWeightedGenotypes W g _)]
    rw [sum_fitnessWeightedGenotypes_mul, gameteFreq, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [diploidAlleleShare]
    ring
  · rw [offspringGenotypeFreq_eq_randomMatingNext, randomMatingNext_eq_hardyWeinberg]

/-- Selection changes allele frequencies by `Cov[W, p]/W̄`: the gamete pool differs
    from the parents by the diploid gene selection formula. -/
theorem gameteFreq_sub_alleleFrequency {W : ι → ℝ} (hW : 𝔼[W] ≠ 0)
    (g : ι → DiploidGenotype l) (a : Allele l) :
    gameteFreq W g a - diploidAlleleFrequency a g = diploidGeneSelection a g W := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hs : ∑ i, W i * diploidAlleleShare a (g i) =
      Fintype.card ι * 𝔼[fun i => W i * diploidAlleleShare a (g i)] := by
    rw [𝔼_eq_sum, mul_div_cancel₀ _ hN]
  have hw : ∑ i, W i = Fintype.card ι * 𝔼[W] := by
    rw [𝔼_eq_sum, mul_div_cancel₀ _ hN]
  unfold diploidGeneSelection
  rw [← diploid_cov_eq_freq_mul_averageExcess, Cov_eq_sub]
  unfold gameteFreq diploidAlleleFrequency
  rw [hs, hw]
  field_simp

end Offspring

/-! ## Realized broods -/

section Brood

variable {L : Loci}

/-- A haplotype `h` is a gamete of genome `g` when it carries, at every locus, one of the two
    alleles `g` carries there, whatever the recombination. -/
def IsGameteOf (h : Haplotype L) (g : DiploidGenotype.MultiLocus L) : Prop :=
  ∀ l, ∃ b, g.at l = DiploidGenotype.mk (h l) b

/-- The offspring `κ` of parents with genomes `g`: each offspring has two parents (the same one
    for selfing) and one gamete from each. -/
structure Brood {ι : Type*} (g : ι → DiploidGenotype.MultiLocus L) (κ : Type*) where
  /-- The two parents of each offspring. -/
  parents : κ → ι × ι
  /-- The gamete each offspring received from each parent. -/
  gametes : κ → Haplotype L × Haplotype L
  /-- The first gamete comes from the first parent (Mendel's first law). -/
  isGameteOf_fst : ∀ k, IsGameteOf (gametes k).1 (g (parents k).1)
  /-- The second gamete comes from the second parent. -/
  isGameteOf_snd : ∀ k, IsGameteOf (gametes k).2 (g (parents k).2)

namespace Brood

variable {ι κ : Type*} {g : ι → DiploidGenotype.MultiLocus L} (b : Brood g κ)

/-- The genome of each offspring: the union of its two gametes. -/
def genome (k : κ) : DiploidGenotype.MultiLocus L :=
  DiploidGenotype.MultiLocus.ofHaplotypes (b.gametes k).1 (b.gametes k).2

/-- At every locus, an offspring carries one allele from each parent. -/
theorem genome_at (k : κ) (l : {x // x ∈ L}) :
    (b.genome k).at l = DiploidGenotype.mk ((b.gametes k).1 l) ((b.gametes k).2 l) :=
  rfl

variable [Fintype κ] [DecidableEq ι]

/-- The number of gametes parent `i` transmitted. -/
noncomputable def gametesFrom (i : ι) : ℝ :=
  ∑ k, ((if (b.parents k).1 = i then 1 else 0) + (if (b.parents k).2 = i then 1 else 0))

/-- The number of those that carry allele `a` at locus `l`. -/
noncomputable def alleleGametesFrom (l : {x // x ∈ L}) (a : Allele l.val) (i : ι) : ℝ :=
  ∑ k, ((if (b.parents k).1 = i then (if (b.gametes k).1 l = a then 1 else 0) else 0) +
    (if (b.parents k).2 = i then (if (b.gametes k).2 l = a then 1 else 0) else 0))

/-- Realized fitness: the offspring of each parent, each offspring counting `1/2` per parent. -/
noncomputable def realizedFitness (i : ι) : ℝ := b.gametesFrom i / 2

/-- The share of a parent's gametes that carry allele `a` at locus `l` (`0` for a parent without
    offspring, Lean's `x / 0 = 0`). -/
noncomputable def transmittedShare (l : {x // x ∈ L}) (a : Allele l.val) (i : ι) : ℝ :=
  b.alleleGametesFrom l a i / b.gametesFrom i

variable [Fintype ι]

/-- Every offspring has two parents: total realized fitness is the number of offspring. -/
theorem sum_realizedFitness : ∑ i, b.realizedFitness i = Fintype.card κ := by
  simp only [realizedFitness, gametesFrom, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp [Finset.sum_add_distrib]

theorem sum_alleleGametesFrom (l : {x // x ∈ L}) (a : Allele l.val) :
    ∑ i, b.alleleGametesFrom l a i =
      ∑ k, ((if (b.gametes k).1 l = a then 1 else 0) +
        (if (b.gametes k).2 l = a then 1 else 0)) := by
  simp only [alleleGametesFrom]
  rw [Finset.sum_comm]
  simp [Finset.sum_add_distrib]

omit [Fintype ι] in
theorem alleleGametesFrom_le (l : {x // x ∈ L}) (a : Allele l.val) (i : ι) :
    b.alleleGametesFrom l a i ≤ b.gametesFrom i :=
  Finset.sum_le_sum fun k _ => by
    apply add_le_add <;> split_ifs <;> norm_num

omit [Fintype ι] in
theorem alleleGametesFrom_nonneg (l : {x // x ∈ L}) (a : Allele l.val) (i : ι) :
    0 ≤ b.alleleGametesFrom l a i :=
  Finset.sum_nonneg fun k _ => by
    apply add_nonneg <;> split_ifs <;> norm_num

omit [Fintype ι] in
theorem realizedFitness_mul_transmittedShare (l : {x // x ∈ L}) (a : Allele l.val) (i : ι) :
    b.realizedFitness i * b.transmittedShare l a i = b.alleleGametesFrom l a i / 2 := by
  unfold realizedFitness transmittedShare
  rcases eq_or_ne (b.gametesFrom i) 0 with h | h
  · have h0 : b.alleleGametesFrom l a i = 0 :=
      le_antisymm (h ▸ b.alleleGametesFrom_le l a i) (b.alleleGametesFrom_nonneg l a i)
    simp [h, h0]
  · field_simp

variable [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace κ]
  [DiscreteMeasurableSpace κ] [Nonempty ι] [Nonempty κ]

/-- The realized change in allele frequency from parents to offspring is gene selection on realized
    fitness plus the deviation from fair segregation, which captures both meiotic drive and
    Mendelian sampling: `Δp = Cov[W, p]/W̄ + 𝔼[W (s - p)]/W̄`, where `s` is the share of each
    parent's gametes that carry the allele (`diploidGeneSelection_gameteShare`). -/
theorem alleleFrequency_offspring_sub (l : {x // x ∈ L}) (a : Allele l.val) :
    diploidAlleleFrequency a (fun k => (b.genome k).at l) -
        diploidAlleleFrequency a (fun i => (g i).at l) =
      diploidGeneSelection a (fun i => (g i).at l) b.realizedFitness +
        (1 / 𝔼[b.realizedFitness]) * 𝔼[fun i => b.realizedFitness i *
          (b.transmittedShare l a i - diploidAlleleShare a ((g i).at l))] := by
  rw [← diploidGeneSelection_gameteShare]
  have hNι : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hNκ : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hW : 𝔼[b.realizedFitness] = Fintype.card κ / Fintype.card ι := by
    rw [𝔼_eq_sum, sum_realizedFitness]
  have hWs : 𝔼[fun i => b.realizedFitness i * b.transmittedShare l a i] =
      (∑ k, ((if (b.gametes k).1 l = a then (1 : ℝ) else 0) +
        (if (b.gametes k).2 l = a then 1 else 0))) / 2 / Fintype.card ι := by
    simp_rw [realizedFitness_mul_transmittedShare]
    rw [𝔼_eq_sum, ← Finset.sum_div, sum_alleleGametesFrom]
  have hoff : diploidAlleleFrequency a (fun k => (b.genome k).at l) =
      (∑ k, ((if (b.gametes k).1 l = a then (1 : ℝ) else 0) +
        (if (b.gametes k).2 l = a then 1 else 0))) / 2 / Fintype.card κ := by
    simp only [diploidAlleleFrequency, diploidAlleleShare, genome_at, DiploidGenotype.dose_mk]
    rw [𝔼_eq_sum, ← Finset.sum_div]
    push_cast
    rfl
  have hsplit : 𝔼[fun i => b.realizedFitness i *
      (b.transmittedShare l a i - diploidAlleleShare a ((g i).at l))] =
      𝔼[fun i => b.realizedFitness i * b.transmittedShare l a i] -
        𝔼[fun i => b.realizedFitness i * diploidAlleleShare a ((g i).at l)] := by
    rw [← 𝔼_sub']
    congr 1
    funext i
    ring
  unfold priceTheorem
  beta_reduce
  rw [Cov_eq_sub, hsplit, hWs, hW, hoff]
  unfold diploidAlleleFrequency
  field_simp
  ring

end Brood

end Brood
