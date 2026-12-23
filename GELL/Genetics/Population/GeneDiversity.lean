module

public import Mathlib.Data.EReal.Basic
public import GELL.Genetics.Population.HardyWeinberg
public import GELL.Mathematics.Frequencies

@[expose] public section

/-!
# Gene diversity across populations

Effective number of alleles (Kimura & Crow 1964), Nei's (1973) decomposition of gene diversity
in subdivided populations (`H_T = H_S + D_ST`, equal and weighted), Wahlund's (1928)
heterozygote deficit, and Nei's (1972) genetic identity `I` and distance `D = -ln I` (single-
and multi-locus, valued in `EReal` so `I = 0` gives `⊤`).

## References

* Kimura, M. & Crow, J. F. (1964). The number of alleles that can be maintained in a finite
  population. *Genetics* 49, 725–738.
* Nei, M. (1972). Genetic distance between populations. *Am. Nat.* 106, 283–292.
* Nei, M. (1973). Analysis of gene diversity in subdivided populations. *PNAS* 70, 3321–3323.
* Nei, M. (1977). F-statistics and analysis of gene diversity in subdivided populations.
  *Ann. Hum. Genet.* 41, 225–233.
* Wahlund, S. (1928). Zusammensetzung von Populationen und Korrelationserscheinungen vom
  Standpunkt der Vererbungslehre aus betrachtet. *Hereditas* 11, 65–106.
* Wright, S. (1951). The genetical structure of populations. *Ann. Eugen.* 15, 323–354.
* Wright, S. (1965). The interpretation of population structure by F-statistics with special
  regard to systems of mating. *Evolution* 19, 395–420.
-/

variable {l : Locus}

/-! ## Effective number of alleles -/

/-- The effective number of alleles: the number of equally frequent alleles that would give the
    same homozygosity as `p`. -/
noncomputable def effectiveNumberOfAlleles (p : AlleleFreq l) : ℝ := 1 / concentration p.freq

/-- The effective number of alleles is the reciprocal of expected homozygosity:
    `n_e = 1 / (1 - H)`. -/
theorem effectiveNumberOfAlleles_eq (p : AlleleFreq l) :
    effectiveNumberOfAlleles p = 1 / (1 - expectedHeterozygosity p) := by
  simp [effectiveNumberOfAlleles, expectedHeterozygosity, concentration]

/-- There is at least one effective allele. -/
theorem one_le_effectiveNumberOfAlleles (p : AlleleFreq l) : 1 ≤ effectiveNumberOfAlleles p :=
  (one_le_div (concentration_pos p.total)).2 (concentration_le_one p.nonneg p.total)

/-- There are never more effective alleles than alleles. -/
theorem effectiveNumberOfAlleles_le_card (p : AlleleFreq l) :
    effectiveNumberOfAlleles p ≤ l.alleles.card := by
  rw [effectiveNumberOfAlleles, div_le_iff₀ (concentration_pos p.total), ← Allele.card_eq]
  exact one_le_card_mul_concentration p.total

/-! ## A subdivided population (equal and arbitrary deme weights) -/

section WeightedSubpopulations

variable {κ : Type*} [Fintype κ]

/-- Weighted pooled allele frequencies across subpopulations with weights `w`
    (e.g. relative deme sizes). -/
def AlleleFreq.poolWeighted (w : FreqDist κ) (P : κ → AlleleFreq l) : AlleleFreq l :=
  w.pool P

/-- Weighted `H_S`: mean gene diversity within subpopulations under weights `w`. -/
noncomputable def geneDiversityWithinWeighted (w : FreqDist κ) (P : κ → AlleleFreq l) : ℝ :=
  w.expect fun k => expectedHeterozygosity (P k)

/-- Weighted `H_T`: gene diversity of the `w`-pooled population. -/
noncomputable def geneDiversityTotalWeighted (w : FreqDist κ) (P : κ → AlleleFreq l) : ℝ :=
  expectedHeterozygosity (AlleleFreq.poolWeighted w P)

/-- Weighted `D_ST`: between-subpopulation gene diversity under weights `w`. -/
noncomputable def geneDiversityBetweenWeighted (w : FreqDist κ) (P : κ → AlleleFreq l) : ℝ :=
  ∑ a, w.var fun k => (P k).freq a

/-- Nei's (1973) decomposition `H_T = H_S + D_ST` for arbitrary deme weights `w`. -/
theorem geneDiversityTotalWeighted_eq (w : FreqDist κ) (P : κ → AlleleFreq l) :
    geneDiversityTotalWeighted w P =
      geneDiversityWithinWeighted w P + geneDiversityBetweenWeighted w P := by
  have hc := w.expect_concentration_pool P
  have hH : (fun k => expectedHeterozygosity (P k))
      = fun k => 1 - concentration (P k).freq := rfl
  unfold geneDiversityTotalWeighted geneDiversityWithinWeighted geneDiversityBetweenWeighted
  rw [hH, w.expect_sub, w.expect_const]
  change w.expect (fun k => concentration (P k).freq) = _ at hc
  rw [hc]
  simp only [expectedHeterozygosity, concentration, AlleleFreq.poolWeighted, AlleleFreq.freq]
  ring

/-- Weighted `G_ST = D_ST / H_T` under deme weights `w` (meaningful when `0 < H_T`; at a
    monomorphic locus `H_T = 0`, Lean's `0 / 0 = 0` returns `0`). -/
noncomputable def geneDifferentiationWeighted (w : FreqDist κ) (P : κ → AlleleFreq l) : ℝ :=
  geneDiversityBetweenWeighted w P / geneDiversityTotalWeighted w P

/-- Differentiation among subpopulations is never negative. -/
theorem geneDiversityBetweenWeighted_nonneg (w : FreqDist κ) (P : κ → AlleleFreq l) :
    0 ≤ geneDiversityBetweenWeighted w P :=
  Finset.sum_nonneg fun _ _ => w.var_nonneg _

/-- Gene diversity within subpopulations is never negative. -/
theorem geneDiversityWithinWeighted_nonneg (w : FreqDist κ) (P : κ → AlleleFreq l) :
    0 ≤ geneDiversityWithinWeighted w P :=
  FreqDist.expect_nonneg fun k => by
    simpa [expectedHeterozygosity, concentration] using
      concentration_le_one (P k).nonneg (P k).total

/-- Differentiation among subpopulations never exceeds the total diversity. -/
theorem geneDiversityBetweenWeighted_le_total (w : FreqDist κ) (P : κ → AlleleFreq l) :
    geneDiversityBetweenWeighted w P ≤ geneDiversityTotalWeighted w P := by
  rw [geneDiversityTotalWeighted_eq]
  linarith [geneDiversityWithinWeighted_nonneg w P]

/-- The gene diversity of the pooled population is never negative. -/
theorem geneDiversityTotalWeighted_nonneg (w : FreqDist κ) (P : κ → AlleleFreq l) :
    0 ≤ geneDiversityTotalWeighted w P :=
  (geneDiversityBetweenWeighted_nonneg w P).trans (geneDiversityBetweenWeighted_le_total w P)

/-- `G_ST` is never negative, whatever the deme weights. -/
theorem geneDifferentiationWeighted_nonneg (w : FreqDist κ) (P : κ → AlleleFreq l) :
    0 ≤ geneDifferentiationWeighted w P :=
  div_nonneg (geneDiversityBetweenWeighted_nonneg w P) (geneDiversityTotalWeighted_nonneg w P)

/-- When total gene diversity is positive (`0 < H_T`), `G_ST ≤ 1`, whatever the deme weights. -/
theorem geneDifferentiationWeighted_le_one {w : FreqDist κ} {P : κ → AlleleFreq l}
    (hT : 0 < geneDiversityTotalWeighted w P) : geneDifferentiationWeighted w P ≤ 1 :=
  (div_le_one hT).2 (geneDiversityBetweenWeighted_le_total w P)

/-- Weighted Wahlund homozygote excess across Hardy–Weinberg demes. -/
theorem wahlund_homozygote_excess_weighted (w : FreqDist κ) (P : κ → AlleleFreq l) :
    w.expect (fun k => ∑ g with DiploidGenotype.IsHomozygous g, hardyWeinberg (P k) g) =
      (∑ g with DiploidGenotype.IsHomozygous g, hardyWeinberg (AlleleFreq.poolWeighted w P) g)
        + geneDiversityBetweenWeighted w P := by
  have hc := w.expect_concentration_pool P
  simp_rw [hardyWeinberg_sum_homozygous]
  exact hc

/-- Weighted Wahlund heterozygote deficit across Hardy–Weinberg demes. -/
theorem wahlund_heterozygote_deficit_weighted (w : FreqDist κ) (P : κ → AlleleFreq l) :
    w.expect (fun k => observedHeterozygosityDist (hardyWeinberg (P k))) =
      expectedHeterozygosity (AlleleFreq.poolWeighted w P) - geneDiversityBetweenWeighted w P := by
  simp_rw [observedHeterozygosityDist_hardyWeinberg]
  change geneDiversityWithinWeighted w P =
    geneDiversityTotalWeighted w P - geneDiversityBetweenWeighted w P
  linarith [geneDiversityTotalWeighted_eq w P]

end WeightedSubpopulations

/-! ### Demes of equal weight

The case of equal weights is the weighted case with the uniform distribution over the demes: the
definitions below are stated with `𝔼` and `Var`, and their theorems come from the weighted ones. -/

variable {κ : Type*} [Fintype κ] [Nonempty κ]

/-- Pooled allele frequencies of the whole population: each allele's frequency averaged over
    subpopulations. -/
noncomputable def AlleleFreq.pool (P : κ → AlleleFreq l) : AlleleFreq l :=
  AlleleFreq.poolWeighted (FreqDist.uniform κ) P

/-- The pooled frequency of an allele is its mean frequency over the subpopulations. -/
@[simp] theorem AlleleFreq.pool_freq (P : κ → AlleleFreq l) (a : Allele l) :
    (AlleleFreq.pool P).freq a = 𝔼[fun k => (P k).freq a] :=
  FreqDist.expect_uniform _

/-- `H_S`: the mean gene diversity within subpopulations. -/
noncomputable def geneDiversityWithin (P : κ → AlleleFreq l) : ℝ :=
  𝔼[fun k => expectedHeterozygosity (P k)]

/-- `H_T`: the gene diversity of the pooled population. -/
noncomputable def geneDiversityTotal (P : κ → AlleleFreq l) : ℝ :=
  expectedHeterozygosity (AlleleFreq.pool P)

/-- `D_ST`: the gene diversity between subpopulations, summed over alleles as the variance
    across subpopulations of each allele's frequency. -/
noncomputable def geneDiversityBetween (P : κ → AlleleFreq l) : ℝ :=
  ∑ a, Var[fun k => (P k).freq a]

/-- `G_ST`: the share of the total gene diversity that lies between subpopulations (meaningful
    when `0 < H_T`; at a monomorphic locus `H_T = 0`, Lean's `0 / 0 = 0` returns `0`). -/
noncomputable def geneDifferentiation (P : κ → AlleleFreq l) : ℝ :=
  geneDiversityBetween P / geneDiversityTotal P

/-- `H_S` among demes of equal weight is the weighted `H_S` with uniform weights. -/
theorem geneDiversityWithin_eq_weighted (P : κ → AlleleFreq l) :
    geneDiversityWithin P = geneDiversityWithinWeighted (FreqDist.uniform κ) P :=
  (FreqDist.expect_uniform _).symm

/-- `H_T` among demes of equal weight is the weighted `H_T` with uniform weights. -/
theorem geneDiversityTotal_eq_weighted (P : κ → AlleleFreq l) :
    geneDiversityTotal P = geneDiversityTotalWeighted (FreqDist.uniform κ) P :=
  rfl

/-- `D_ST` among demes of equal weight is the weighted `D_ST` with uniform weights. -/
theorem geneDiversityBetween_eq_weighted (P : κ → AlleleFreq l) :
    geneDiversityBetween P = geneDiversityBetweenWeighted (FreqDist.uniform κ) P := by
  simp only [geneDiversityBetween, geneDiversityBetweenWeighted, FreqDist.var_uniform]

/-- `G_ST` among demes of equal weight is the weighted `G_ST` with uniform weights. -/
theorem geneDifferentiation_eq_weighted (P : κ → AlleleFreq l) :
    geneDifferentiation P = geneDifferentiationWeighted (FreqDist.uniform κ) P := by
  rw [geneDifferentiation, geneDifferentiationWeighted, geneDiversityBetween_eq_weighted,
    geneDiversityTotal_eq_weighted]

/-- Nei's (1973) decomposition: `H_T = H_S + D_ST`. -/
theorem geneDiversityTotal_eq (P : κ → AlleleFreq l) :
    geneDiversityTotal P = geneDiversityWithin P + geneDiversityBetween P := by
  rw [geneDiversityTotal_eq_weighted, geneDiversityWithin_eq_weighted,
    geneDiversityBetween_eq_weighted]
  exact geneDiversityTotalWeighted_eq _ P

omit [Nonempty κ] in
/-- `D_ST` is never negative. -/
theorem geneDiversityBetween_nonneg (P : κ → AlleleFreq l) : 0 ≤ geneDiversityBetween P :=
  Finset.sum_nonneg fun _ _ => Var_nonneg _

/-- `H_S` is never negative. -/
theorem geneDiversityWithin_nonneg (P : κ → AlleleFreq l) : 0 ≤ geneDiversityWithin P := by
  rw [geneDiversityWithin_eq_weighted]
  exact geneDiversityWithinWeighted_nonneg _ P

/-- Differentiation among subpopulations never exceeds the total diversity. -/
theorem geneDiversityBetween_le_total (P : κ → AlleleFreq l) :
    geneDiversityBetween P ≤ geneDiversityTotal P := by
  rw [geneDiversityBetween_eq_weighted, geneDiversityTotal_eq_weighted]
  exact geneDiversityBetweenWeighted_le_total _ P

/-- `H_T` is never negative. -/
theorem geneDiversityTotal_nonneg (P : κ → AlleleFreq l) : 0 ≤ geneDiversityTotal P :=
  le_trans (geneDiversityBetween_nonneg P) (geneDiversityBetween_le_total P)

/-- `G_ST` is never negative. -/
theorem geneDifferentiation_nonneg (P : κ → AlleleFreq l) : 0 ≤ geneDifferentiation P :=
  div_nonneg (geneDiversityBetween_nonneg P) (geneDiversityTotal_nonneg P)

/-- When total gene diversity is positive (`0 < H_T`), `G_ST ≤ 1`. -/
theorem geneDifferentiation_le_one {P : κ → AlleleFreq l} (hT : 0 < geneDiversityTotal P) :
    geneDifferentiation P ≤ 1 :=
  (div_le_one hT).2 (geneDiversityBetween_le_total P)

/-! ## Wahlund's (1928) principle and `G_ST` -/

/-- Pooling Hardy–Weinberg demes increases homozygosity by `D_ST = ∑ Var(p_a)` (Wahlund 1928). -/
theorem wahlund_homozygote_excess (P : κ → AlleleFreq l) :
    𝔼[fun k => ∑ g with DiploidGenotype.IsHomozygous g, hardyWeinberg (P k) g] =
      (∑ g with DiploidGenotype.IsHomozygous g, hardyWeinberg (AlleleFreq.pool P) g)
        + geneDiversityBetween P := by
  rw [← FreqDist.expect_uniform, geneDiversityBetween_eq_weighted]
  exact wahlund_homozygote_excess_weighted _ P

/-- Mean heterozygosity across Hardy–Weinberg demes falls below pooled `H_T` by `D_ST`. -/
theorem wahlund_heterozygote_deficit (P : κ → AlleleFreq l) :
    𝔼[fun k => observedHeterozygosityDist (hardyWeinberg (P k))] =
      expectedHeterozygosity (AlleleFreq.pool P) - geneDiversityBetween P := by
  rw [← FreqDist.expect_uniform, geneDiversityBetween_eq_weighted]
  exact wahlund_heterozygote_deficit_weighted _ P

/-- The empirical heterozygote-deficit statistic `(H_T - H_O) / H_T` equals Nei's `G_ST` across
    Hardy–Weinberg demes (the descriptive multi-allelic analogue of Wright's `F_ST`;
    Wright 1951, 1965). -/
theorem wrightFST_eq_geneDifferentiation (P : κ → AlleleFreq l) :
    (expectedHeterozygosity (AlleleFreq.pool P) -
        𝔼[fun k => observedHeterozygosityDist (hardyWeinberg (P k))]) /
      expectedHeterozygosity (AlleleFreq.pool P) = geneDifferentiation P := by
  rw [wahlund_heterozygote_deficit]
  unfold geneDifferentiation geneDiversityTotal
  ring

/-- Multi-locus `G_ST` as `(∑ D_ST) / (∑ H_T)` (Nei 1973, 1977), meaningful when at least one
    locus is polymorphic (`0 < ∑ H_T`; monomorphic loci contribute `0` to both sums, and if all
    loci are monomorphic `0 / 0 = 0`). -/
noncomputable def multiLocusGeneDifferentiation {M : Type*} [Fintype M] {L : M → Locus}
    (P : (m : M) → κ → AlleleFreq (L m)) : ℝ :=
  (∑ m, geneDiversityBetween (P m)) / (∑ m, geneDiversityTotal (P m))

/-- Multi-locus `G_ST` is never negative. -/
theorem multiLocusGeneDifferentiation_nonneg {M : Type*} [Fintype M] {L : M → Locus}
    (P : (m : M) → κ → AlleleFreq (L m)) : 0 ≤ multiLocusGeneDifferentiation P :=
  div_nonneg (Finset.sum_nonneg fun m _ => geneDiversityBetween_nonneg (P m))
    (Finset.sum_nonneg fun m _ => geneDiversityTotal_nonneg (P m))

/-- When at least one locus is polymorphic in the pooled population (`0 < ∑ H_T`), multi-locus
    `G_ST ≤ 1`. -/
theorem multiLocusGeneDifferentiation_le_one {M : Type*} [Fintype M] {L : M → Locus}
    {P : (m : M) → κ → AlleleFreq (L m)} (hT : 0 < ∑ m, geneDiversityTotal (P m)) :
    multiLocusGeneDifferentiation P ≤ 1 :=
  (div_le_one hT).2 (Finset.sum_le_sum fun m _ => geneDiversityBetween_le_total (P m))

/-! ## Genetic identity and distance between two populations -/

/-- The distance `-ln I` of an identity `I`, in `EReal` so that `I = 0` gives `⊤`. -/
noncomputable def identityDistance (I : ℝ) : EReal :=
  if I = 0 then ⊤ else ((-Real.log I : ℝ) : EReal)

/-- An identity of `1` is a distance of `0`. -/
@[simp] theorem identityDistance_one : identityDistance 1 = 0 := by
  simp [identityDistance]

/-- The distance of an identity between `0` and `1` is never negative. -/
theorem identityDistance_nonneg {I : ℝ} (h0 : 0 ≤ I) (h1 : I ≤ 1) : 0 ≤ identityDistance I := by
  unfold identityDistance
  split_ifs
  · exact le_top
  · exact EReal.coe_nonneg.2 (neg_nonneg.2 (Real.log_nonpos h0 h1))

/-- The distance is infinite exactly when the identity vanishes. -/
theorem identityDistance_eq_top_iff {I : ℝ} : identityDistance I = ⊤ ↔ I = 0 := by
  unfold identityDistance
  split_ifs with h0 <;> simp [h0]

/-- For a positive identity, `-ln I = 0` exactly when `I = 1`. -/
theorem neg_log_eq_zero_iff_of_pos {I : ℝ} (hpos : 0 < I) : -Real.log I = 0 ↔ I = 1 := by
  rw [neg_eq_zero, Real.log_eq_zero]
  constructor
  · rintro (h | h | h)
    · linarith
    · exact h
    · linarith
  · exact fun h => Or.inr (Or.inl h)

/-- The distance vanishes exactly when the identity is `1`. -/
theorem identityDistance_eq_zero_iff {I : ℝ} (h0 : 0 ≤ I) : identityDistance I = 0 ↔ I = 1 := by
  unfold identityDistance
  split_ifs with hI
  · simp only [EReal.top_ne_zero, false_iff]
    rw [hI]
    exact zero_ne_one
  · rw [← EReal.coe_zero, EReal.coe_eq_coe_iff]
    exact neg_log_eq_zero_iff_of_pos (h0.lt_of_ne' hI)


/-- Nei's (1972) normalized genetic identity `I = J_XY / √(J_X J_Y)` at a single locus. -/
noncomputable def geneticIdentity (x y : AlleleFreq l) : ℝ := cosineSimilarity x.freq y.freq

/-- Nei's (1972) standard genetic distance `D = -ln I`, in `EReal` so `I = 0` gives `⊤`. -/
noncomputable def geneticDistance (x y : AlleleFreq l) : EReal :=
  identityDistance (geneticIdentity x y)

/-- Real-valued Nei genetic distance `-ln I` for populations sharing at least one allele
    (`0 < geneticIdentity x y`). -/
noncomputable def finiteGeneticDistance (x y : AlleleFreq l) : ℝ :=
  -Real.log (geneticIdentity x y)

/-- Genetic identity is symmetric. -/
theorem geneticIdentity_comm (x y : AlleleFreq l) : geneticIdentity x y = geneticIdentity y x :=
  cosineSimilarity_comm _ _

/-- A population is genetically identical to itself. -/
theorem geneticIdentity_self (x : AlleleFreq l) : geneticIdentity x x = 1 :=
  cosineSimilarity_self (concentration_pos x.total).ne'

/-- Genetic identity is at most `1`. -/
theorem geneticIdentity_le_one (x y : AlleleFreq l) : geneticIdentity x y ≤ 1 :=
  cosineSimilarity_le_one _ _

/-- Genetic identity is never negative. -/
theorem geneticIdentity_nonneg (x y : AlleleFreq l) : 0 ≤ geneticIdentity x y :=
  cosineSimilarity_nonneg x.nonneg y.nonneg

/-- Two populations have genetic identity `1` if and only if they have the same allele
    frequencies. -/
theorem geneticIdentity_eq_one_iff (x y : AlleleFreq l) :
    geneticIdentity x y = 1 ↔ x = y := by
  rw [geneticIdentity, cosineSimilarity_eq_one_iff x.total y.total]
  exact ⟨FreqDist.ext, congrArg AlleleFreq.freq⟩

/-- Genetic identity vanishes if and only if the two populations share no alleles. -/
theorem geneticIdentity_eq_zero_iff (x y : AlleleFreq l) :
    geneticIdentity x y = 0 ↔ ∀ a, x.freq a = 0 ∨ y.freq a = 0 := by
  have hden : 0 < Real.sqrt (concentration x.freq * concentration y.freq) :=
    Real.sqrt_pos.2 (mul_pos (concentration_pos x.total) (concentration_pos y.total))
  rw [geneticIdentity, cosineSimilarity, div_eq_zero_iff, or_iff_left hden.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun a _ => mul_nonneg (x.nonneg a) (y.nonneg a))]
  simp [mul_eq_zero]

/-- A population is at distance zero from itself. -/
@[simp] theorem geneticDistance_self (x : AlleleFreq l) : geneticDistance x x = 0 := by
  simp [geneticDistance, geneticIdentity_self]

/-- Genetic distance is never negative. -/
theorem geneticDistance_nonneg (x y : AlleleFreq l) : 0 ≤ geneticDistance x y :=
  identityDistance_nonneg (geneticIdentity_nonneg x y) (geneticIdentity_le_one x y)

/-- Genetic distance is infinite (`⊤`) if and only if the two populations share no alleles. -/
theorem geneticDistance_eq_top_iff (x y : AlleleFreq l) :
    geneticDistance x y = ⊤ ↔ ∀ a, x.freq a = 0 ∨ y.freq a = 0 := by
  rw [← geneticIdentity_eq_zero_iff]
  exact identityDistance_eq_top_iff

/-- Genetic distance is zero if and only if the two populations have identical allele
    frequencies. -/
theorem geneticDistance_eq_zero_iff (x y : AlleleFreq l) :
    geneticDistance x y = 0 ↔ x = y := by
  rw [geneticDistance, identityDistance_eq_zero_iff (geneticIdentity_nonneg x y),
    geneticIdentity_eq_one_iff]

/-- For two populations that share an allele, the real-valued distance is the distance. -/
theorem geneticDistance_eq_coe {x y : AlleleFreq l} (hpos : 0 < geneticIdentity x y) :
    geneticDistance x y = (finiteGeneticDistance x y : EReal) :=
  ite_eq_right hpos.ne'

/-- The real-valued distance of two populations that share an allele is zero if and only if they
    have identical allele frequencies. -/
theorem finiteGeneticDistance_eq_zero_iff {x y : AlleleFreq l} (hpos : 0 < geneticIdentity x y) :
    finiteGeneticDistance x y = 0 ↔ x = y := by
  rw [finiteGeneticDistance, neg_log_eq_zero_iff_of_pos hpos, geneticIdentity_eq_one_iff]

/-! ### Nei's (1972) multi-locus genetic identity and distance -/

section MultiLocusNei

/-- Nei's (1972) multi-locus genetic identity `I = J_XY / √(J_X J_Y)`, summed across all
    surveyed loci (polymorphic and monomorphic) before taking the ratio. -/
noncomputable def multiLocusGeneticIdentity {M : Type*} [Fintype M] {L : M → Locus}
    (X Y : (m : M) → AlleleFreq (L m)) : ℝ :=
  (∑ m, ∑ a, (X m).freq a * (Y m).freq a) /
    Real.sqrt ((∑ m, concentration (X m).freq) * (∑ m, concentration (Y m).freq))

/-- Nei's (1972) multi-locus standard genetic distance `D = -ln I` in `EReal`. -/
noncomputable def multiLocusGeneticDistance {M : Type*} [Fintype M] {L : M → Locus}
    (X Y : (m : M) → AlleleFreq (L m)) : EReal :=
  identityDistance (multiLocusGeneticIdentity X Y)

/-- Multi-locus genetic identity is the cosine similarity of the allele frequencies at all loci
    taken together. -/
theorem multiLocusGeneticIdentity_eq_cosine {M : Type*} [Fintype M] {L : M → Locus}
    (X Y : (m : M) → AlleleFreq (L m)) :
    multiLocusGeneticIdentity X Y =
      cosineSimilarity (fun s : (m : M) × Allele (L m) => (X s.1).freq s.2)
        (fun s => (Y s.1).freq s.2) := by
  simp only [multiLocusGeneticIdentity, cosineSimilarity, concentration, Fintype.sum_sigma]

/-- A population is identical to itself, over any panel of loci. -/
theorem multiLocusGeneticIdentity_self {M : Type*} [Fintype M] [Nonempty M] {L : M → Locus}
    (X : (m : M) → AlleleFreq (L m)) :
    multiLocusGeneticIdentity X X = 1 := by
  rw [multiLocusGeneticIdentity_eq_cosine]
  refine cosineSimilarity_self ?_
  rw [concentration, Fintype.sum_sigma]
  exact (Finset.sum_pos (fun m _ => concentration_pos (X m).total) Finset.univ_nonempty).ne'

/-- Multi-locus genetic identity is never negative. -/
theorem multiLocusGeneticIdentity_nonneg {M : Type*} [Fintype M] {L : M → Locus}
    (X Y : (m : M) → AlleleFreq (L m)) :
    0 ≤ multiLocusGeneticIdentity X Y := by
  rw [multiLocusGeneticIdentity_eq_cosine]
  exact cosineSimilarity_nonneg (fun s => (X s.1).nonneg s.2) (fun s => (Y s.1).nonneg s.2)

/-- Multi-locus genetic identity is symmetric. -/
theorem multiLocusGeneticIdentity_comm {M : Type*} [Fintype M] {L : M → Locus}
    (X Y : (m : M) → AlleleFreq (L m)) :
    multiLocusGeneticIdentity X Y = multiLocusGeneticIdentity Y X := by
  rw [multiLocusGeneticIdentity_eq_cosine, multiLocusGeneticIdentity_eq_cosine]
  exact cosineSimilarity_comm _ _

/-- Multi-locus genetic identity is at most `1`. -/
theorem multiLocusGeneticIdentity_le_one {M : Type*} [Fintype M] {L : M → Locus}
    (X Y : (m : M) → AlleleFreq (L m)) :
    multiLocusGeneticIdentity X Y ≤ 1 := by
  rw [multiLocusGeneticIdentity_eq_cosine]
  exact cosineSimilarity_le_one _ _

/-- Multi-locus genetic identity vanishes iff the two populations share no alleles at any locus
    (for a non-empty locus panel `M`). -/
theorem multiLocusGeneticIdentity_eq_zero_iff {M : Type*} [Fintype M] [Nonempty M] {L : M → Locus}
    (X Y : (m : M) → AlleleFreq (L m)) :
    multiLocusGeneticIdentity X Y = 0 ↔ ∀ m a, (X m).freq a = 0 ∨ (Y m).freq a = 0 := by
  have hx : 0 < ∑ m, concentration (X m).freq :=
    Finset.sum_pos (fun m _ => concentration_pos (X m).total) Finset.univ_nonempty
  have hy : 0 < ∑ m, concentration (Y m).freq :=
    Finset.sum_pos (fun m _ => concentration_pos (Y m).total) Finset.univ_nonempty
  have hden : 0 < Real.sqrt ((∑ m, concentration (X m).freq) * (∑ m, concentration (Y m).freq)) :=
    Real.sqrt_pos.2 (mul_pos hx hy)
  rw [multiLocusGeneticIdentity, div_eq_zero_iff, or_iff_left hden.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun m _ => Finset.sum_nonneg fun a _ =>
      mul_nonneg ((X m).nonneg a) ((Y m).nonneg a))]
  constructor
  · intro h m a
    have hm := h m (Finset.mem_univ m)
    have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
      mul_nonneg ((X m).nonneg b) ((Y m).nonneg b))).1 hm a (Finset.mem_univ a)
    exact mul_eq_zero.1 ha
  · intro h m _
    exact Finset.sum_eq_zero fun a _ => mul_eq_zero.2 (h m a)

/-- Multi-locus genetic identity equals `1` iff the two populations have identical allele
    frequencies at every locus (for a non-empty locus panel `M`). -/
theorem multiLocusGeneticIdentity_eq_one_iff {M : Type*} [Fintype M] [Nonempty M] {L : M → Locus}
    (X Y : (m : M) → AlleleFreq (L m)) :
    multiLocusGeneticIdentity X Y = 1 ↔ X = Y := by
  have hN : (0 : ℝ) < Fintype.card M := Nat.cast_pos.mpr Fintype.card_pos
  have hsumX : ∑ s : (m : M) × Allele (L m), (X s.1).freq s.2 / Fintype.card M = 1 := by
    rw [Fintype.sum_sigma]
    simp_rw [← Finset.sum_div, FreqDist.total]
    simp [hN.ne']
  have hsumY : ∑ s : (m : M) × Allele (L m), (Y s.1).freq s.2 / Fintype.card M = 1 := by
    rw [Fintype.sum_sigma]
    simp_rw [← Finset.sum_div, FreqDist.total]
    simp [hN.ne']
  let fx : ((m : M) × Allele (L m)) → ℝ := fun s => (X s.1).freq s.2
  let fy : ((m : M) × Allele (L m)) → ℝ := fun s => (Y s.1).freq s.2
  let c : ℝ := (Fintype.card M : ℝ)⁻¹
  have hscale : multiLocusGeneticIdentity X Y =
      cosineSimilarity (fun s => fx s / Fintype.card M)
        (fun s => fy s / Fintype.card M) := by
    rw [multiLocusGeneticIdentity_eq_cosine]
    have h1 := cosineSimilarity_smul_left (p := fx) (q := fy) (c := c) (inv_pos.2 hN)
    have h2 := cosineSimilarity_smul_left (p := fy) (q := fun s => c * fx s) (c := c) (inv_pos.2 hN)
    calc
      cosineSimilarity fx fy
        = cosineSimilarity (fun s => c * fx s) fy := h1.symm
      _ = cosineSimilarity fy (fun s => c * fx s) := cosineSimilarity_comm _ _
      _ = cosineSimilarity (fun s => c * fy s) (fun s => c * fx s) := h2.symm
      _ = cosineSimilarity (fun s => c * fx s) (fun s => c * fy s) := cosineSimilarity_comm _ _
      _ = _ := by simp only [div_eq_inv_mul, c, fx, fy]
  rw [hscale, cosineSimilarity_eq_one_iff hsumX hsumY]
  constructor
  · intro heq
    funext m
    ext a
    have hs := congrFun heq ⟨m, a⟩
    exact (div_left_inj₀ hN.ne').1 hs
  · rintro rfl; rfl

/-- A population is at distance zero from itself, over any panel of loci. -/
@[simp] theorem multiLocusGeneticDistance_self {M : Type*} [Fintype M] [Nonempty M]
    {L : M → Locus} (X : (m : M) → AlleleFreq (L m)) :
    multiLocusGeneticDistance X X = 0 := by
  simp [multiLocusGeneticDistance, multiLocusGeneticIdentity_self]

/-- Multi-locus genetic distance is never negative. -/
theorem multiLocusGeneticDistance_nonneg {M : Type*} [Fintype M] {L : M → Locus}
    (X Y : (m : M) → AlleleFreq (L m)) :
    0 ≤ multiLocusGeneticDistance X Y :=
  identityDistance_nonneg (multiLocusGeneticIdentity_nonneg X Y)
    (multiLocusGeneticIdentity_le_one X Y)

/-- Multi-locus genetic distance is infinite exactly when the two populations share no allele at
    any locus. -/
theorem multiLocusGeneticDistance_eq_top_iff {M : Type*} [Fintype M] [Nonempty M]
    {L : M → Locus} (X Y : (m : M) → AlleleFreq (L m)) :
    multiLocusGeneticDistance X Y = ⊤ ↔ ∀ m a, (X m).freq a = 0 ∨ (Y m).freq a = 0 := by
  rw [← multiLocusGeneticIdentity_eq_zero_iff]
  exact identityDistance_eq_top_iff

/-- Multi-locus genetic distance is zero exactly when the two populations have the same allele
    frequencies at every locus. -/
theorem multiLocusGeneticDistance_eq_zero_iff {M : Type*} [Fintype M] [Nonempty M]
    {L : M → Locus} (X Y : (m : M) → AlleleFreq (L m)) :
    multiLocusGeneticDistance X Y = 0 ↔ X = Y := by
  rw [multiLocusGeneticDistance,
    identityDistance_eq_zero_iff (multiLocusGeneticIdentity_nonneg X Y),
    multiLocusGeneticIdentity_eq_one_iff]

end MultiLocusNei
