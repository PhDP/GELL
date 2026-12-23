module

public import GELL.Genetics.Population.AlleleClass
public import GELL.Genetics.Population.HardyWeinberg
public import GELL.Genetics.PriceTheorem

@[expose] public section

/-!
# Gene selection and Fisher's average excess

Derives allele-frequency change `Δp̄ = p̄ a_A / W̄` from the Price theorem (Fisher 1930, 1941;
Queller 2017). The derivation holds for any nonnegative score of individuals
(`cov_eq_mean_mul_scoreAverageExcess`, `priceTheorem_eq_scoreSelection`); allele copies
(`AlleleClass`) and diploid individuals (`DiploidGenotype.dose / 2`) are two such scores.

Under Mendel's first law a diploid transmits each of its two copies to half of its gametes
(`DiploidGenotype.gametes`), so that the mean change from parent to gamete in the share of an
allele is zero and gene selection needs no assumption on transmission
(`diploidGeneSelection_of_mendelian`); with any other share of gametes, meiotic drive or Mendelian
sampling, the excess transmission is added (`diploidGeneSelection_gameteShare`).

## References

* Fisher, R. A. (1930). *The Genetical Theory of Natural Selection*. Clarendon Press.
* Fisher, R. A. (1941). Average excess and average effect of a gene substitution.
  *Ann. Eugen.* 11, 53–63.
* Queller, D. C. (2017). Fundamental theorems of evolution. *Am. Nat.* 189, 345–353.
-/

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-! ## Any nonnegative score -/

/-- The average excess in fitness of a score `s`: the deviation of fitness from its mean, averaged
    over individuals weighted by their score (`0` when every score is `0`, a junk value under
    Lean's `0 / 0 = 0`). -/
noncomputable def scoreAverageExcess (s w : ι → ℝ) : ℝ :=
  (∑ i, s i * (w i - 𝔼[w])) / ∑ i, s i

/-- `Cov[w, s] = E[s] · a_s` for any nonnegative score. No presence assumption is needed: if
    every score is `0`, both sides are `0`. -/
theorem cov_eq_mean_mul_scoreAverageExcess {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (w : ι → ℝ) :
    Cov[w, s] = 𝔼[s] * scoreAverageExcess s w := by
  by_cases h : ∑ i, s i = 0
  · -- Every score is 0, so both sides are 0.
    have h0 : s = fun _ => 0 :=
      funext fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hs i).mp h i (Finset.mem_univ i)
    rw [h0]
    simp [Cov_const_right]
  · have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Cov_eq_𝔼_mul_sub]
    unfold scoreAverageExcess
    simp_rw [𝔼_eq_sum]
    field_simp
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- The gene-selection formula for a score: `E[s] · a_s / E[w]`. Algebraically valid for any
    `w : ι → ℝ` (`E[w] = 0` gives `0 = 0`); biologically, Wrightian fitness satisfies `0 ≤ w i`
    and `0 < E[w]`. -/
noncomputable def scoreSelection (s w : ι → ℝ) : ℝ :=
  (𝔼[s] * scoreAverageExcess s w) / 𝔼[w]

/-- Without transmission bias, the Price theorem for a nonnegative score is the gene-selection
    formula. -/
theorem priceTheorem_eq_scoreSelection {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (w : ι → ℝ) {δ : ι → ℝ}
    (h : NoTransmissionBias δ) : priceTheorem w s δ = scoreSelection s w := by
  rw [priceTheorem_of_noTransmissionBias w s h, selectionDifferential,
    cov_eq_mean_mul_scoreAverageExcess hs, scoreSelection]
  ring

/-! ## Haploid / allele-copy view -/

/-- Fisher's average excess of the focal allele in fitness: the average excess of the allelic
    score (`0` when the focal allele is absent). -/
noncomputable def averageExcess (allele : ι → AlleleClass) (w : ι → ℝ) : ℝ :=
  scoreAverageExcess (fun i => (allelicScore (allele i) : ℝ)) w

/-- `Cov[w, p] = E[p] · a_A`. No presence assumption is needed: if the focal allele is
    absent, every score is 0 and both sides are 0. -/
theorem allelic_cov_eq_freq_mul_averageExcess (allele : ι → AlleleClass) (w : ι → ℝ) :
    Cov[w, fun i => (allelicScore (allele i) : ℝ)]
      = alleleFrequency allele * averageExcess allele w :=
  cov_eq_mean_mul_scoreAverageExcess (fun _ => Nat.cast_nonneg _) w

/-- The gene-selection (average-excess) formula: `p · a_A / E[w]`. -/
noncomputable def geneSelection (allele : ι → AlleleClass) (w : ι → ℝ) : ℝ :=
  (alleleFrequency allele * averageExcess allele w) / 𝔼[w]

/-- Gene selection from the Price theorem, ignoring its second term (no transmission bias). -/
theorem geneSelection_derivation (w δ : ι → ℝ) (allele : ι → AlleleClass)
    -- Ignoring the second term of the Price theorem:
    (h_bias : NoTransmissionBias δ) :
    priceTheorem w (fun i => (allelicScore (allele i) : ℝ)) δ = geneSelection allele w :=
  priceTheorem_eq_scoreSelection (fun _ => Nat.cast_nonneg _) w h_bias

/-- The allele frequencies of a finite haploid population `g : ι → HaploidGenotype l`: the share
    of its individuals that carry each allele. -/
noncomputable def alleleFreqOfHaploidPop {l : Locus} (g : ι → HaploidGenotype l) : AlleleFreq l :=
  (FreqDist.uniform ι).map g

/-- In a haploid population, the frequency of an allele is the frequency of the allele of
    interest when copies are classed against it (`alleleFrequency`). -/
theorem alleleFreqOfHaploidPop_freq {l : Locus} (g : ι → HaploidGenotype l) (a : Allele l) :
    (alleleFreqOfHaploidPop g).freq a = alleleFrequency fun i => AlleleClass.ofAllele a (g i) := by
  have h := FreqDist.expect_map (FreqDist.uniform ι) g fun b => if b = a then (1 : ℝ) else 0
  rw [FreqDist.expect_uniform] at h
  have hscore : (fun i => (allelicScore (AlleleClass.ofAllele a (g i)) : ℝ)) =
      fun i => if g i = a then (1 : ℝ) else 0 := by
    funext i
    by_cases hi : g i = a <;> simp [AlleleClass.ofAllele, allelicScore, hi]
  rw [alleleFrequency, hscore, ← h]
  simp [FreqDist.expect, alleleFreqOfHaploidPop, AlleleFreq.freq]

/-! ## Diploid individual view (`DiploidGenotype.dose`) -/

section Diploid

variable {l : Locus}

/-- Individual allelic fraction `dose a g / 2` (`0`, `1/2`, or `1`) carried by a diploid. -/
noncomputable def diploidAlleleShare (a : Allele l) (g : DiploidGenotype l) : ℝ :=
  (DiploidGenotype.dose a g : ℝ) / 2

/-- A share is never negative. -/
theorem diploidAlleleShare_nonneg (a : Allele l) (g : DiploidGenotype l) :
    0 ≤ diploidAlleleShare a g := by
  unfold diploidAlleleShare
  positivity

/-- Average excess in fitness of allele `a` across diploid individuals, weighting each
    individual by the share of its locus copies that are `a` (`0` when no individual carries
    `a`). -/
noncomputable def diploidAverageExcess (a : Allele l) (g : ι → DiploidGenotype l) (w : ι → ℝ) :
    ℝ :=
  scoreAverageExcess (fun i => diploidAlleleShare a (g i)) w

/-- Diploid `Cov[w, share] = p_a · a_A`. No presence assumption is needed: if no individual
    carries `a`, every share is 0 and both sides are 0. -/
theorem diploid_cov_eq_freq_mul_averageExcess (a : Allele l) (g : ι → DiploidGenotype l)
    (w : ι → ℝ) :
    Cov[w, fun i => diploidAlleleShare a (g i)]
      = (alleleFreqOfPop g).freq a * diploidAverageExcess a g w := by
  rw [alleleFreqOfPop_freq]
  exact cov_eq_mean_mul_scoreAverageExcess (fun i => diploidAlleleShare_nonneg a (g i)) w

/-- Diploid gene-selection formula `p_a · a_A / W̄`. -/
noncomputable def diploidGeneSelection (a : Allele l) (g : ι → DiploidGenotype l) (w : ι → ℝ) :
    ℝ :=
  ((alleleFreqOfPop g).freq a * diploidAverageExcess a g w) / 𝔼[w]

/-- Diploid allele-frequency change from the Price theorem under unbiased transmission (`δ = 0`,
    i.e. fair Mendelian segregation counting gametes as descendants; see
    `diploidGeneSelection_of_mendelian`). -/
theorem diploidGeneSelection_derivation (a : Allele l) (g : ι → DiploidGenotype l) (w δ : ι → ℝ)
    (h_bias : NoTransmissionBias δ) :
    priceTheorem w (fun i => diploidAlleleShare a (g i)) δ = diploidGeneSelection a g w := by
  rw [diploidGeneSelection, alleleFreqOfPop_freq]
  exact priceTheorem_eq_scoreSelection (fun i => diploidAlleleShare_nonneg a (g i)) w h_bias

/-- Gene selection is the selection differential of the share of the allele. -/
theorem selectionDifferential_diploidAlleleShare (a : Allele l) (g : ι → DiploidGenotype l)
    (w : ι → ℝ) :
    selectionDifferential w (fun i => diploidAlleleShare a (g i)) =
      diploidGeneSelection a g w := by
  rw [← diploidGeneSelection_derivation a g w 0 rfl, priceTheorem_of_noTransmissionBias w _ rfl]

/-! ## Mendel's first law -/

/-- The mean change from a parent to its gametes in the share of allele `a`, under fair
    segregation: the share among its gametes less its own share. -/
noncomputable def mendelianShareChange (a : Allele l) (g : ι → DiploidGenotype l) : ι → ℝ :=
  fun i => (g i).gametes.freq a - diploidAlleleShare a (g i)

omit [Fintype ι] [Nonempty ι] in
/-- Fair segregation has no transmission bias: a parent's gametes carry an allele in the share
    the parent does. -/
theorem noTransmissionBias_mendelianShareChange (a : Allele l) (g : ι → DiploidGenotype l) :
    NoTransmissionBias (mendelianShareChange a g) := by
  funext i
  rw [mendelianShareChange, DiploidGenotype.gametes_freq]
  exact sub_self _

/-- Under fair Mendelian segregation, the mean parent-to-gamete change in focal allele share is
    identically zero (`δ = 0`), deriving `diploidGeneSelection` from the Price theorem without
    assuming `NoTransmissionBias`. -/
theorem diploidGeneSelection_of_mendelian (a : Allele l) (g : ι → DiploidGenotype l)
    (w : ι → ℝ) :
    priceTheorem w (fun i => diploidAlleleShare a (g i)) (mendelianShareChange a g) =
      diploidGeneSelection a g w :=
  diploidGeneSelection_derivation a g w _ (noTransmissionBias_mendelianShareChange a g)

/-- With arbitrary gamete allele share `s` (meiotic drive or Mendelian sampling), diploid
    allele-frequency change equals `diploidGeneSelection` plus the fitness-weighted excess
    transmission `(1 / E[w]) * E[w (s - share)]`. -/
theorem diploidGeneSelection_gameteShare (a : Allele l) (g : ι → DiploidGenotype l)
    (w s : ι → ℝ) :
    priceTheorem w (fun i => diploidAlleleShare a (g i))
        (fun i => s i - diploidAlleleShare a (g i)) =
      diploidGeneSelection a g w +
        (1 / 𝔼[w]) * 𝔼[fun i => w i * (s i - diploidAlleleShare a (g i))] := by
  unfold priceTheorem diploidGeneSelection
  rw [diploid_cov_eq_freq_mul_averageExcess a g w]
  ring

end Diploid
