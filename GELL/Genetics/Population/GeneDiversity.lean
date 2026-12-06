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
  AlleleFreq.ofFreqDist (w.pool fun k => (P k).toFreqDist)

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
  have hc := w.expect_concentration_pool (fun k => (P k).toFreqDist)
  have hH : (fun k => expectedHeterozygosity (P k))
      = fun k => 1 - concentration (P k).freq := rfl
  unfold geneDiversityTotalWeighted geneDiversityWithinWeighted geneDiversityBetweenWeighted
  rw [hH, w.expect_sub, w.expect_const]
  simp only [AlleleFreq.toFreqDist_prob] at hc
  rw [hc]
  simp only [expectedHeterozygosity, concentration, AlleleFreq.poolWeighted, AlleleFreq.ofFreqDist,
    FreqDist.pool, AlleleFreq.toFreqDist_prob]
  ring

/-- Weighted `G_ST = D_ST / H_T` under deme weights `w` (meaningful when `0 < H_T`; at a
    monomorphic locus `H_T = 0`, Lean's `0 / 0 = 0` returns `0`). -/
noncomputable def geneDifferentiationWeighted (w : FreqDist κ) (P : κ → AlleleFreq l) : ℝ :=
  geneDiversityBetweenWeighted w P / geneDiversityTotalWeighted w P

/-- Weighted Wahlund homozygote excess across Hardy–Weinberg demes. -/
theorem wahlund_homozygote_excess_weighted (w : FreqDist κ) (P : κ → AlleleFreq l) :
    w.expect (fun k => ∑ g with DiploidGenotype.IsHomozygous g, hardyWeinberg (P k) g) =
      (∑ g with DiploidGenotype.IsHomozygous g, hardyWeinberg (AlleleFreq.poolWeighted w P) g)
        + geneDiversityBetweenWeighted w P := by
  have hc := w.expect_concentration_pool (fun k => (P k).toFreqDist)
  simp_rw [sum_homozygous]
  exact hc

/-- Weighted Wahlund heterozygote deficit across Hardy–Weinberg demes. -/
theorem wahlund_heterozygote_deficit_weighted (w : FreqDist κ) (P : κ → AlleleFreq l) :
    w.expect (fun k => observedHeterozygosityDist (hardyWeinberg (P k))) =
      expectedHeterozygosity (AlleleFreq.poolWeighted w P) - geneDiversityBetweenWeighted w P := by
  simp_rw [observedHeterozygosityDist, sum_heterozygous]
  change geneDiversityWithinWeighted w P =
    geneDiversityTotalWeighted w P - geneDiversityBetweenWeighted w P
  linarith [geneDiversityTotalWeighted_eq w P]

end WeightedSubpopulations

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]

/-- Pooled allele frequencies of the whole population: each allele's frequency averaged over
    subpopulations. -/
noncomputable def AlleleFreq.pool (P : κ → AlleleFreq l) : AlleleFreq l :=
  AlleleFreq.ofFreqDist ((FreqDist.uniform κ).pool fun k => (P k).toFreqDist)

@[simp] theorem AlleleFreq.pool_freq (P : κ → AlleleFreq l) (a : Allele l) :
    (AlleleFreq.pool P).freq a = 𝔼[fun k => (P k).freq a] := by
  simp [AlleleFreq.pool, FreqDist.pool, FreqDist.expect_uniform]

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

/-- Nei's (1973) decomposition: `H_T = H_S + D_ST`. -/
theorem geneDiversityTotal_eq (P : κ → AlleleFreq l) :
    geneDiversityTotal P = geneDiversityWithin P + geneDiversityBetween P := by
  have h := 𝔼_concentration (fun k => (P k).freq)
  unfold concentration at h
  unfold geneDiversityTotal geneDiversityWithin geneDiversityBetween expectedHeterozygosity
  simp_rw [𝔼_sub', 𝔼_const, h, AlleleFreq.pool_freq]
  ring

/-- `G_ST`: the share of the total gene diversity that lies between subpopulations (meaningful
    when `0 < H_T`; at a monomorphic locus `H_T = 0`, Lean's `0 / 0 = 0` returns `0`). -/
noncomputable def geneDifferentiation (P : κ → AlleleFreq l) : ℝ :=
  geneDiversityBetween P / geneDiversityTotal P

omit [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem geneDiversityBetween_nonneg (P : κ → AlleleFreq l) : 0 ≤ geneDiversityBetween P :=
  Finset.sum_nonneg fun _ _ => Var_nonneg _

theorem geneDiversityWithin_nonneg (P : κ → AlleleFreq l) : 0 ≤ geneDiversityWithin P := by
  refine le_𝔼_of_forall_le fun k => ?_
  simpa [expectedHeterozygosity, concentration] using
    concentration_le_one (P k).nonneg (P k).total

/-- Differentiation among subpopulations never exceeds the total diversity. -/
theorem geneDiversityBetween_le_total (P : κ → AlleleFreq l) :
    geneDiversityBetween P ≤ geneDiversityTotal P := by
  rw [geneDiversityTotal_eq]
  linarith [geneDiversityWithin_nonneg P]

theorem geneDiversityTotal_nonneg (P : κ → AlleleFreq l) : 0 ≤ geneDiversityTotal P :=
  le_trans (geneDiversityBetween_nonneg P) (geneDiversityBetween_le_total P)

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
  have h := 𝔼_concentration (fun k => (P k).freq)
  unfold concentration at h
  simp_rw [sum_homozygous, h, AlleleFreq.pool_freq, geneDiversityBetween]

/-- Mean heterozygosity across Hardy–Weinberg demes falls below pooled `H_T` by `D_ST`. -/
theorem wahlund_heterozygote_deficit (P : κ → AlleleFreq l) :
    𝔼[fun k => observedHeterozygosityDist (hardyWeinberg (P k))] =
      expectedHeterozygosity (AlleleFreq.pool P) - geneDiversityBetween P := by
  simp_rw [observedHeterozygosityDist, sum_heterozygous]
  change geneDiversityWithin P = geneDiversityTotal P - geneDiversityBetween P
  linarith [geneDiversityTotal_eq P]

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
noncomputable def multiLocusGeneDifferentiation {μ : Type*} [Fintype μ] {L : μ → Locus}
    (P : (m : μ) → κ → AlleleFreq (L m)) : ℝ :=
  (∑ m, geneDiversityBetween (P m)) / (∑ m, geneDiversityTotal (P m))

/-! ## Genetic identity and distance between two populations -/

/-- Nei's (1972) normalized genetic identity `I = J_XY / √(J_X J_Y)` at a single locus. -/
noncomputable def geneticIdentity (x y : AlleleFreq l) : ℝ := cosineSimilarity x.freq y.freq

/-- Nei's (1972) standard genetic distance `D = -ln I`, in `EReal` so `I = 0` gives `⊤`. -/
noncomputable def geneticDistance (x y : AlleleFreq l) : EReal :=
  if geneticIdentity x y = 0 then ⊤ else ((-Real.log (geneticIdentity x y) : ℝ) : EReal)

/-- Real-valued Nei genetic distance `-ln I` for populations sharing at least one allele
    (`0 < geneticIdentity x y`). -/
noncomputable def finiteGeneticDistance (x y : AlleleFreq l) : ℝ :=
  -Real.log (geneticIdentity x y)

theorem geneticIdentity_comm (x y : AlleleFreq l) : geneticIdentity x y = geneticIdentity y x :=
  cosineSimilarity_comm _ _

/-- A population is genetically identical to itself. -/
theorem geneticIdentity_self (x : AlleleFreq l) : geneticIdentity x x = 1 :=
  cosineSimilarity_self (concentration_pos x.total).ne'

theorem geneticIdentity_le_one (x y : AlleleFreq l) : geneticIdentity x y ≤ 1 :=
  cosineSimilarity_le_one _ _

theorem geneticIdentity_nonneg (x y : AlleleFreq l) : 0 ≤ geneticIdentity x y :=
  cosineSimilarity_nonneg x.nonneg y.nonneg

/-- Two populations have genetic identity `1` if and only if they have the same allele
    frequencies. -/
theorem geneticIdentity_eq_one_iff (x y : AlleleFreq l) :
    geneticIdentity x y = 1 ↔ x = y := by
  rw [geneticIdentity, cosineSimilarity_eq_one_iff x.total y.total]
  exact ⟨AlleleFreq.ext, congrArg AlleleFreq.freq⟩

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
theorem geneticDistance_nonneg (x y : AlleleFreq l) : 0 ≤ geneticDistance x y := by
  unfold geneticDistance
  split_ifs with h0
  · exact le_top
  · exact EReal.coe_nonneg.2 (neg_nonneg.2
      (Real.log_nonpos (geneticIdentity_nonneg x y) (geneticIdentity_le_one x y)))

/-- Genetic distance is infinite (`⊤`) if and only if the two populations share no alleles. -/
theorem geneticDistance_eq_top_iff (x y : AlleleFreq l) :
    geneticDistance x y = ⊤ ↔ ∀ a, x.freq a = 0 ∨ y.freq a = 0 := by
  rw [← geneticIdentity_eq_zero_iff]
  unfold geneticDistance
  split_ifs with h0
  · simp [h0]
  · simp [h0]

/-- Genetic distance is zero if and only if the two populations have identical allele
    frequencies. -/
theorem geneticDistance_eq_zero_iff (x y : AlleleFreq l) :
    geneticDistance x y = 0 ↔ x = y := by
  unfold geneticDistance
  split_ifs with h0
  · simp only [EReal.top_ne_zero, false_iff]
    rintro rfl
    rw [geneticIdentity_self] at h0
    exact one_ne_zero h0
  · rw [← EReal.coe_zero, EReal.coe_eq_coe_iff, neg_eq_zero]
    have hpos : 0 < geneticIdentity x y :=
      (geneticIdentity_nonneg x y).lt_of_ne' h0
    rw [Real.log_eq_zero]
    constructor
    · rintro (h | h | h)
      · linarith
      · exact (geneticIdentity_eq_one_iff x y).1 h
      · linarith
    · rintro rfl
      exact Or.inr (Or.inl (geneticIdentity_self x))

theorem finiteGeneticDistance_eq_zero_iff {x y : AlleleFreq l} (hpos : 0 < geneticIdentity x y) :
    finiteGeneticDistance x y = 0 ↔ x = y := by
  rw [finiteGeneticDistance, neg_eq_zero, Real.log_eq_zero]
  constructor
  · rintro (h | h | h)
    · linarith
    · exact (geneticIdentity_eq_one_iff x y).1 h
    · linarith
  · rintro rfl
    exact Or.inr (Or.inl (geneticIdentity_self x))

/-! ### Nei's (1972) multi-locus genetic identity and distance -/

section MultiLocusNei

/-- Nei's (1972) multi-locus genetic identity `I = J_XY / √(J_X J_Y)`, summed across all
    surveyed loci (polymorphic and monomorphic) before taking the ratio. -/
noncomputable def multiLocusGeneticIdentity {μ : Type*} [Fintype μ] {L : μ → Locus}
    (X Y : (m : μ) → AlleleFreq (L m)) : ℝ :=
  (∑ m, ∑ a, (X m).freq a * (Y m).freq a) /
    Real.sqrt ((∑ m, concentration (X m).freq) * (∑ m, concentration (Y m).freq))

/-- Nei's (1972) multi-locus standard genetic distance `D = -ln I` in `EReal`. -/
noncomputable def multiLocusGeneticDistance {μ : Type*} [Fintype μ] {L : μ → Locus}
    (X Y : (m : μ) → AlleleFreq (L m)) : EReal :=
  if multiLocusGeneticIdentity X Y = 0 then ⊤
  else ((-Real.log (multiLocusGeneticIdentity X Y) : ℝ) : EReal)

theorem multiLocusGeneticIdentity_eq_cosine {μ : Type*} [Fintype μ] {L : μ → Locus}
    (X Y : (m : μ) → AlleleFreq (L m)) :
    multiLocusGeneticIdentity X Y =
      cosineSimilarity (fun s : (m : μ) × Allele (L m) => (X s.1).freq s.2)
        (fun s => (Y s.1).freq s.2) := by
  simp only [multiLocusGeneticIdentity, cosineSimilarity, concentration, Fintype.sum_sigma]

theorem multiLocusGeneticIdentity_self {μ : Type*} [Fintype μ] [Nonempty μ] {L : μ → Locus}
    (X : (m : μ) → AlleleFreq (L m)) :
    multiLocusGeneticIdentity X X = 1 := by
  rw [multiLocusGeneticIdentity_eq_cosine]
  refine cosineSimilarity_self ?_
  rw [concentration, Fintype.sum_sigma]
  exact (Finset.sum_pos (fun m _ => concentration_pos (X m).total) Finset.univ_nonempty).ne'

theorem multiLocusGeneticIdentity_nonneg {μ : Type*} [Fintype μ] {L : μ → Locus}
    (X Y : (m : μ) → AlleleFreq (L m)) :
    0 ≤ multiLocusGeneticIdentity X Y := by
  rw [multiLocusGeneticIdentity_eq_cosine]
  exact cosineSimilarity_nonneg (fun s => (X s.1).nonneg s.2) (fun s => (Y s.1).nonneg s.2)

theorem multiLocusGeneticIdentity_comm {μ : Type*} [Fintype μ] {L : μ → Locus}
    (X Y : (m : μ) → AlleleFreq (L m)) :
    multiLocusGeneticIdentity X Y = multiLocusGeneticIdentity Y X := by
  rw [multiLocusGeneticIdentity_eq_cosine, multiLocusGeneticIdentity_eq_cosine]
  exact cosineSimilarity_comm _ _

theorem multiLocusGeneticIdentity_le_one {μ : Type*} [Fintype μ] {L : μ → Locus}
    (X Y : (m : μ) → AlleleFreq (L m)) :
    multiLocusGeneticIdentity X Y ≤ 1 := by
  rw [multiLocusGeneticIdentity_eq_cosine]
  exact cosineSimilarity_le_one _ _

/-- Multi-locus genetic identity vanishes iff the two populations share no alleles at any locus
    (for a non-empty locus panel `μ`). -/
theorem multiLocusGeneticIdentity_eq_zero_iff {μ : Type*} [Fintype μ] [Nonempty μ] {L : μ → Locus}
    (X Y : (m : μ) → AlleleFreq (L m)) :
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
    frequencies at every locus (for a non-empty locus panel `μ`). -/
theorem multiLocusGeneticIdentity_eq_one_iff {μ : Type*} [Fintype μ] [Nonempty μ] {L : μ → Locus}
    (X Y : (m : μ) → AlleleFreq (L m)) :
    multiLocusGeneticIdentity X Y = 1 ↔ X = Y := by
  have hN : (0 : ℝ) < Fintype.card μ := Nat.cast_pos.mpr Fintype.card_pos
  have hsumX : ∑ s : (m : μ) × Allele (L m), (X s.1).freq s.2 / Fintype.card μ = 1 := by
    rw [Fintype.sum_sigma]
    simp_rw [← Finset.sum_div, AlleleFreq.total]
    simp [hN.ne']
  have hsumY : ∑ s : (m : μ) × Allele (L m), (Y s.1).freq s.2 / Fintype.card μ = 1 := by
    rw [Fintype.sum_sigma]
    simp_rw [← Finset.sum_div, AlleleFreq.total]
    simp [hN.ne']
  let fx : ((m : μ) × Allele (L m)) → ℝ := fun s => (X s.1).freq s.2
  let fy : ((m : μ) × Allele (L m)) → ℝ := fun s => (Y s.1).freq s.2
  let c : ℝ := (Fintype.card μ : ℝ)⁻¹
  have hscale : multiLocusGeneticIdentity X Y =
      cosineSimilarity (fun s => fx s / Fintype.card μ)
        (fun s => fy s / Fintype.card μ) := by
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

@[simp] theorem multiLocusGeneticDistance_self {μ : Type*} [Fintype μ] [Nonempty μ]
    {L : μ → Locus} (X : (m : μ) → AlleleFreq (L m)) :
    multiLocusGeneticDistance X X = 0 := by
  simp [multiLocusGeneticDistance, multiLocusGeneticIdentity_self]

theorem multiLocusGeneticDistance_nonneg {μ : Type*} [Fintype μ] {L : μ → Locus}
    (X Y : (m : μ) → AlleleFreq (L m)) :
    0 ≤ multiLocusGeneticDistance X Y := by
  unfold multiLocusGeneticDistance
  split_ifs with h0
  · exact le_top
  · exact EReal.coe_nonneg.2 (neg_nonneg.2
      (Real.log_nonpos (multiLocusGeneticIdentity_nonneg X Y)
        (multiLocusGeneticIdentity_le_one X Y)))

theorem multiLocusGeneticDistance_eq_top_iff {μ : Type*} [Fintype μ] [Nonempty μ]
    {L : μ → Locus} (X Y : (m : μ) → AlleleFreq (L m)) :
    multiLocusGeneticDistance X Y = ⊤ ↔ ∀ m a, (X m).freq a = 0 ∨ (Y m).freq a = 0 := by
  rw [← multiLocusGeneticIdentity_eq_zero_iff]
  unfold multiLocusGeneticDistance
  split_ifs with h0 <;> simp [h0]

theorem multiLocusGeneticDistance_eq_zero_iff {μ : Type*} [Fintype μ] [Nonempty μ]
    {L : μ → Locus} (X Y : (m : μ) → AlleleFreq (L m)) :
    multiLocusGeneticDistance X Y = 0 ↔ X = Y := by
  unfold multiLocusGeneticDistance
  split_ifs with h0
  · simp only [EReal.top_ne_zero, false_iff]
    rintro rfl
    rw [multiLocusGeneticIdentity_self] at h0
    exact one_ne_zero h0
  · rw [← EReal.coe_zero, EReal.coe_eq_coe_iff, neg_eq_zero]
    have hpos : 0 < multiLocusGeneticIdentity X Y :=
      (multiLocusGeneticIdentity_nonneg X Y).lt_of_ne' h0
    rw [Real.log_eq_zero]
    constructor
    · rintro (h | h | h)
      · linarith
      · exact (multiLocusGeneticIdentity_eq_one_iff X Y).1 h
      · linarith
    · rintro rfl
      exact Or.inr (Or.inl (multiLocusGeneticIdentity_self X))

end MultiLocusNei
