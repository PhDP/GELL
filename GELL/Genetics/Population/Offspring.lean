module

public import GELL.Genetics.Population.GeneSelection

@[expose] public section

/-!
# Offspring genomes

From the fitness of parents to the genomes of their offspring, whatever determines that fitness.
An offspring's genome is one gamete from each parent (Mendel 1866).

**Expected offspring.** Each individual contributes a share of the gametes of the next generation
through its male function and a share through its female function: the two are the same shares for
hermaphrodites that give as much through both, and concern different individuals with separate
sexes. When the gametes unite at random, offspring genotypes are those of random union between
the two pools of gametes (`offspringGenotypeFreq_eq_twoSexZygotes`), in Hardy–Weinberg
proportions when the pools are the same (`offspringGenotypeFreq_eq_hardyWeinberg`). When the
shares are proportional to fitness, a gamete pool differs from the parents by `Cov[W, p]/W̄`
(`gametePool_freq_sub`).

**Realized broods.** A brood gives each offspring two parents and one gamete from each, whatever
the recombination (`Brood`). The realized change in allele frequency is gene selection on realized
fitness plus the deviation from fair segregation, which captures both meiotic drive and Mendelian
sampling (`alleleFrequency_offspring_sub`).

## References

* Mendel, G. (1866). Versuche über Pflanzen-Hybriden. *Verh. Naturforsch. Ver. Brünn* 4, 3–47.
-/

/-! ## Expected offspring -/

section Offspring

variable {ι : Type*} [Fintype ι] {l : Locus}

/-- The pool of gametes of parents with genotypes `g`, each of which contributes a share `c i` of
    them, under fair segregation. -/
noncomputable def gametePool (c : FreqDist ι) (g : ι → DiploidGenotype l) : AlleleFreq l :=
  c.pool fun i => (g i).gametes

/-- An allele's frequency in the pool of gametes is its mean share in the parents, each counted by
    its contribution. -/
theorem gametePool_freq (c : FreqDist ι) (g : ι → DiploidGenotype l) (a : Allele l) :
    (gametePool c g).freq a = c.expect fun i => diploidAlleleShare a (g i) := by
  have h := FreqDist.expect_pool c (fun i => (g i).gametes) fun x => if x = a then 1 else 0
  simp only [FreqDist.expect_ite_eq] at h
  exact h.trans (congrArg c.expect (funext fun i => (g i).gametes_freq a))

/-- Expected offspring genotype frequencies when gametes unite at random, individual `i`
    contributing a share `cm i` of the sperm and a share `cf i` of the eggs (Mendel's first law,
    `mendelianSegregation`). -/
noncomputable def offspringGenotypeFreq (cm cf : FreqDist ι) (g : ι → DiploidGenotype l) :
    GenotypeFreq l :=
  (cm.prod cf).pool fun p => mendelianSegregation (g p.1) (g p.2)

/-- Pairs of parents that unite at random give the zygotes of a random union between their pools
    of gametes. -/
theorem offspringGenotypeFreq_eq_twoSexZygotes (cm cf : FreqDist ι) (g : ι → DiploidGenotype l) :
    offspringGenotypeFreq cm cf g = twoSexZygotes (gametePool cm g) (gametePool cf g) := by
  refine FreqDist.ext_expect fun x => ?_
  simp only [offspringGenotypeFreq, gametePool, mendelianSegregation, FreqDist.expect_pool,
    FreqDist.expect_prod, expect_twoSexZygotes]
  exact congrArg cm.expect (funext fun i => FreqDist.expect_comm _ _ _)

/-- One generation of the life cycle at a locus: when individuals contribute as much through both
    sexual functions, offspring genotypes are in Hardy–Weinberg proportions at the allele
    frequencies of the gamete pool. -/
theorem offspringGenotypeFreq_eq_hardyWeinberg (c : FreqDist ι) (g : ι → DiploidGenotype l) :
    offspringGenotypeFreq c c g = hardyWeinberg (gametePool c g) :=
  offspringGenotypeFreq_eq_twoSexZygotes c c g

/-- The allele frequencies of the offspring are midway between those of the sperm and of the
    eggs. -/
theorem alleleFreqOfDist_offspringGenotypeFreq (cm cf : FreqDist ι) (g : ι → DiploidGenotype l) :
    alleleFreqOfDist (offspringGenotypeFreq cm cf g) =
      FreqDist.midpoint (gametePool cm g) (gametePool cf g) := by
  rw [offspringGenotypeFreq_eq_twoSexZygotes, alleleFreqOfDist_twoSexZygotes]

/-- **Selection changes allele frequencies by `Cov[W, p]/W̄`**: when parents contribute gametes in
    proportion to their fitness, the gamete pool differs from the parents by the diploid gene
    selection formula. -/
theorem gametePool_freq_sub [Nonempty ι] {W : ι → ℝ} (h0 : ∀ i, 0 ≤ W i) (hW : ∑ i, W i ≠ 0)
    (g : ι → DiploidGenotype l) (a : Allele l) :
    (gametePool (FreqDist.normalize W h0 hW) g).freq a - (alleleFreqOfPop g).freq a =
      diploidGeneSelection a g W := by
  have hW' : 𝔼[W] ≠ 0 := by
    rw [𝔼_eq_sum]
    exact div_ne_zero hW (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [gametePool_freq, expect_normalize_eq_selectedMean, selectedMean_eq hW',
    selectionDifferential_diploidAlleleShare, alleleFreqOfPop_freq]
  exact add_sub_cancel_left _ _

end Offspring

/-! ## Realized broods -/

section RealizedBroods

variable {L : Loci}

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

/-- The gametes that carry an allele, counted over the parents, are those counted over the
    offspring. -/
theorem sum_alleleGametesFrom (l : {x // x ∈ L}) (a : Allele l.val) :
    ∑ i, b.alleleGametesFrom l a i =
      ∑ k, ((if (b.gametes k).1 l = a then 1 else 0) +
        (if (b.gametes k).2 l = a then 1 else 0)) := by
  simp only [alleleGametesFrom]
  rw [Finset.sum_comm]
  simp [Finset.sum_add_distrib]

omit [Fintype ι] in
/-- A parent transmits an allele in at most all of its gametes. -/
theorem alleleGametesFrom_le (l : {x // x ∈ L}) (a : Allele l.val) (i : ι) :
    b.alleleGametesFrom l a i ≤ b.gametesFrom i :=
  Finset.sum_le_sum fun k _ => by
    apply add_le_add <;> split_ifs <;> norm_num

omit [Fintype ι] in
/-- A count of gametes is never negative. -/
theorem alleleGametesFrom_nonneg (l : {x // x ∈ L}) (a : Allele l.val) (i : ι) :
    0 ≤ b.alleleGametesFrom l a i :=
  Finset.sum_nonneg fun k _ => by
    apply add_nonneg <;> split_ifs <;> norm_num

omit [Fintype ι] in
/-- Realized fitness times the transmitted share is half the number of gametes that carry the
    allele. -/
theorem realizedFitness_mul_transmittedShare (l : {x // x ∈ L}) (a : Allele l.val) (i : ι) :
    b.realizedFitness i * b.transmittedShare l a i = b.alleleGametesFrom l a i / 2 := by
  unfold realizedFitness transmittedShare
  rcases eq_or_ne (b.gametesFrom i) 0 with h | h
  · have h0 : b.alleleGametesFrom l a i = 0 :=
      le_antisymm (h ▸ b.alleleGametesFrom_le l a i) (b.alleleGametesFrom_nonneg l a i)
    simp [h, h0]
  · field_simp

variable [Nonempty ι] [Nonempty κ]

/-- The realized change in allele frequency from parents to offspring is gene selection on realized
    fitness plus the deviation from fair segregation, which captures both meiotic drive and
    Mendelian sampling: `Δp = Cov[W, p]/W̄ + 𝔼[W (s - p)]/W̄`, where `s` is the share of each
    parent's gametes that carry the allele (`diploidGeneSelection_gameteShare`). -/
theorem alleleFrequency_offspring_sub (l : {x // x ∈ L}) (a : Allele l.val) :
    (alleleFreqOfPop fun k => (b.genome k).at l).freq a -
        (alleleFreqOfPop fun i => (g i).at l).freq a =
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
  have hoff : (alleleFreqOfPop fun k => (b.genome k).at l).freq a =
      (∑ k, ((if (b.gametes k).1 l = a then (1 : ℝ) else 0) +
        (if (b.gametes k).2 l = a then 1 else 0))) / 2 / Fintype.card κ := by
    simp only [alleleFreqOfPop_freq, genome_at, DiploidGenotype.dose_mk]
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
  rw [Cov_eq_sub, hsplit, hWs, hW, hoff, alleleFreqOfPop_freq]
  simp only [diploidAlleleShare]
  field_simp
  ring

end Brood

end RealizedBroods
