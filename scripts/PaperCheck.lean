import GELL

/-!
# Paper signature verification

Type-checks every definition and theorem signature cited in *Formalizing Evolutionary
Quantitative Genetics* and *Growing a Library of Theories and Theorems for Biodiversity*
against the compiled `GELL` library. Any rename or signature drift breaks this script
immediately.

Run from the project folder with `lake env lean scripts/PaperCheck.lean`.
-/

section PaperSignatures

variable {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
variable {l l₁ l₂ : Locus}

-- Core structures (`AlleleFreq.lean`, `Genotype.lean`)
example (p : AlleleFreq l) : ∃ a, 0 < p.freq a := p.exists_pos
example (g : DiploidGenotype l) : ∑ a, DiploidGenotype.dose a g = 2 := DiploidGenotype.sum_dose g

-- Section 3.1: Mendelian Principles, Hardy–Weinberg, Linkage Disequilibrium & Gene Diversity
example (p : AlleleFreq l) (F : DiploidGenotype l → ℝ) :
    ∑ g, F g * hardyWeinberg p g =
      ∑ ab : Allele l × Allele l, F (DiploidGenotype.mk ab.1 ab.2) * (p.freq ab.1 * p.freq ab.2) :=
  sum_mul_hardyWeinberg p F
example (p : AlleleFreq l) : ∑ g, hardyWeinberg p g = 1 := hardyWeinberg_sum_eq_one p
example (p : AlleleFreq l) (a : Allele l) :
    ∑ g, (DiploidGenotype.dose a g : ℝ) / 2 * hardyWeinberg p g = p.freq a :=
  alleleFreq_of_hardyWeinberg p a
example (P : DiploidGenotype l → ℝ) (hP0 : ∀ g, 0 ≤ P g) (hP1 : ∑ g, P g = 1)
    (g : DiploidGenotype l) :
    randomMatingNext P g = hardyWeinberg (alleleFreqOfDist P hP0 hP1) g :=
  randomMatingNext_eq_hardyWeinberg P hP0 hP1 g
example (P : DiploidGenotype l → ℝ) (hP0 : ∀ g, 0 ≤ P g) (hP1 : ∑ g, P g = 1) :
    alleleFreqOfDist (randomMatingNext P)
      (fun g => by rw [randomMatingNext_eq_hardyWeinberg P hP0 hP1]; exact hardyWeinberg_nonneg _ g)
      (by simp_rw [randomMatingNext_eq_hardyWeinberg P hP0 hP1]; exact hardyWeinberg_sum_eq_one _) =
      alleleFreqOfDist P hP0 hP1 :=
  alleleFreqOfDist_randomMatingNext P hP0 hP1
example (P : DiploidGenotype l → ℝ) (hP0 : ∀ g, 0 ≤ P g) (hP1 : ∑ g, P g = 1)
    (g : DiploidGenotype l) :
    randomMatingNext (randomMatingNext P) g = randomMatingNext P g :=
  randomMatingNext_idem P hP0 hP1 g
example (Pm Pf : DiploidGenotype l → ℝ)
    (hPm0 : ∀ g, 0 ≤ Pm g) (hPm1 : ∑ g, Pm g = 1)
    (hPf0 : ∀ g, 0 ≤ Pf g) (hPf1 : ∑ g, Pf g = 1) (g : DiploidGenotype l) :
    twoSexRandomMatingNext Pm Pf g =
      twoSexZygotes (alleleFreqOfDist Pm hPm0 hPm1) (alleleFreqOfDist Pf hPf0 hPf1) g :=
  twoSexRandomMatingNext_eq Pm Pf hPm0 hPm1 hPf0 hPf1 g
example (pm pf : AlleleFreq l) :
    alleleFreqOfDist (twoSexZygotes pm pf) (twoSexZygotes_nonneg pm pf)
      (twoSexZygotes_sum_eq_one pm pf) = AlleleFreq.midpoint pm pf :=
  alleleFreqOfDist_twoSexZygotes pm pf
example (pm pf : AlleleFreq l) (a : Allele l) :
    twoSexZygotes pm pf (DiploidGenotype.mk a a) =
      (AlleleFreq.midpoint pm pf).freq a ^ 2 - ((pm.freq a - pf.freq a) / 2) ^ 2 :=
  twoSexZygotes_homozygous pm pf a
example (pm pf : AlleleFreq l) :
    observedHeterozygosityDist (twoSexZygotes pm pf) =
      expectedHeterozygosity (AlleleFreq.midpoint pm pf) +
        (1 / 4) * ∑ a, (pm.freq a - pf.freq a) ^ 2 :=
  twoSexZygotes_heterozygote_excess pm pf
example (pm pf : AlleleFreq l) :
    expectedHeterozygosity (AlleleFreq.midpoint pm pf) ≤
      observedHeterozygosityDist (twoSexZygotes pm pf) :=
  expectedHeterozygosity_le_twoSexZygotes pm pf
example (pm pf : AlleleFreq l) (g : DiploidGenotype l) :
    randomMatingNext (twoSexZygotes pm pf) g = hardyWeinberg (AlleleFreq.midpoint pm pf) g :=
  twoSex_generation2_eq_hardyWeinberg pm pf g
example {P : DiploidGenotype l → ℝ} {p : AlleleFreq l} (h : IsHardyWeinberg P p)
    (hH : 0 < expectedHeterozygosity p) :
    inbreedingCoeffDist P h.nonneg h.sum_eq_one = 0 :=
  h.inbreedingCoeffDist_eq_zero hH
example {κ : Type*} [Fintype κ] {L : κ → Locus}
    (P : (k : κ) → DiploidGenotype (L k) → ℝ)
    (hP0 : ∀ k g, 0 ≤ P k g) (hP1 : ∀ k, ∑ g, P k g = 1) :
    multiLocusFIS P hP0 hP1 =
      1 - (∑ k, observedHeterozygosityDist (P k)) /
        (∑ k, expectedHeterozygosity (alleleFreqOfDist (P k) (hP0 k) (hP1 k))) := rfl

-- Gene diversity & Wahlund (`GeneDiversity.lean`)
example (p : AlleleFreq l) :
    effectiveNumberOfAlleles p = 1 / (1 - expectedHeterozygosity p) :=
  effectiveNumberOfAlleles_eq p
example (p : AlleleFreq l) : 1 ≤ effectiveNumberOfAlleles p :=
  one_le_effectiveNumberOfAlleles p
example (p : AlleleFreq l) : effectiveNumberOfAlleles p ≤ l.alleles.card :=
  effectiveNumberOfAlleles_le_card p
example {κ : Type*} [Fintype κ] (w : FreqDist κ) (P : κ → AlleleFreq l) :
    geneDiversityTotalWeighted w P =
      geneDiversityWithinWeighted w P + geneDiversityBetweenWeighted w P :=
  geneDiversityTotalWeighted_eq w P
example (P : ι → AlleleFreq l) :
    geneDiversityTotal P = geneDiversityWithin P + geneDiversityBetween P :=
  geneDiversityTotal_eq P
example (P : ι → AlleleFreq l) :
    𝔼[fun k => ∑ g with DiploidGenotype.IsHomozygous g, hardyWeinberg (P k) g] =
      (∑ g with DiploidGenotype.IsHomozygous g, hardyWeinberg (AlleleFreq.pool P) g) +
        geneDiversityBetween P :=
  wahlund_homozygote_excess P
example (P : ι → AlleleFreq l) :
    𝔼[fun k => observedHeterozygosityDist (hardyWeinberg (P k))] =
      expectedHeterozygosity (AlleleFreq.pool P) - geneDiversityBetween P :=
  wahlund_heterozygote_deficit P
example {κ : Type*} [Fintype κ] (w : FreqDist κ) (P : κ → AlleleFreq l) :
    w.expect (fun k => observedHeterozygosityDist (hardyWeinberg (P k))) =
      expectedHeterozygosity (AlleleFreq.poolWeighted w P) - geneDiversityBetweenWeighted w P :=
  wahlund_heterozygote_deficit_weighted w P
example (P : ι → AlleleFreq l) :
    (expectedHeterozygosity (AlleleFreq.pool P) -
        𝔼[fun k => observedHeterozygosityDist (hardyWeinberg (P k))]) /
      expectedHeterozygosity (AlleleFreq.pool P) = geneDifferentiation P :=
  wrightFST_eq_geneDifferentiation P
example (P : ι → AlleleFreq l) : 0 ≤ geneDifferentiation P := geneDifferentiation_nonneg P
example {P : ι → AlleleFreq l} (hT : 0 < geneDiversityTotal P) :
    geneDifferentiation P ≤ 1 := geneDifferentiation_le_one hT
example {μ : Type*} [Fintype μ] [Nonempty μ] {L : μ → Locus}
    (X Y : (m : μ) → AlleleFreq (L m)) :
    multiLocusGeneticDistance X Y = 0 ↔ X = Y :=
  multiLocusGeneticDistance_eq_zero_iff X Y
example {μ : Type*} [Fintype μ] [Nonempty μ] {L : μ → Locus}
    (X Y : (m : μ) → AlleleFreq (L m)) :
    multiLocusGeneticDistance X Y = ⊤ ↔ ∀ m a, (X m).freq a = 0 ∨ (Y m).freq a = 0 :=
  multiLocusGeneticDistance_eq_top_iff X Y

-- Mendel's second law & two-locus linkage disequilibrium (`LinkageDisequilibrium.lean`)
example (P : TwoLocusFreq l₁ l₂) (b : Allele l₂) :
    ∑ a : Allele l₁, P.linkageDiseq a b = 0 := TwoLocusFreq.sum_linkageDiseq_left P b
example (P : TwoLocusFreq l₁ l₂) (a : Allele l₁) :
    ∑ b : Allele l₂, P.linkageDiseq a b = 0 := TwoLocusFreq.sum_linkageDiseq_right P a
example (b₁ b₂ : BiallelicLocus) (P : TwoLocusFreq b₁.locus b₂.locus) :
    P.linkageDiseq b₁.alleleA b₂.alleleA =
      P.prob (b₁.alleleA, b₂.alleleA) * P.prob (b₁.allelea, b₂.allelea) -
        P.prob (b₁.alleleA, b₂.allelea) * P.prob (b₁.allelea, b₂.alleleA) :=
  TwoLocusFreq.linkageDiseq_eq_det b₁ b₂ P
example (r : ℝ) (P : TwoLocusFreq l₁ l₂) (a : Allele l₁) (b : Allele l₂) :
    ∑ h₁, ∑ h₂, P.prob h₁ * P.prob h₂ * TwoLocusFreq.gameteTransmission r h₁ h₂ (a, b) =
      (1 - r) * P.prob (a, b) + r * ((P.marginal₁).freq a * (P.marginal₂).freq b) :=
  TwoLocusFreq.sum_gameteTransmission_eq r P a b
example (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (P : TwoLocusFreq l₁ l₂) :
    (P.recombinationNext r hr0 hr1).marginal₁ = P.marginal₁ :=
  TwoLocusFreq.recombinationNext_marginal₁ r hr0 hr1 P
example (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (P : TwoLocusFreq l₁ l₂) :
    (P.recombinationNext r hr0 hr1).marginal₂ = P.marginal₂ :=
  TwoLocusFreq.recombinationNext_marginal₂ r hr0 hr1 P
example (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (P : TwoLocusFreq l₁ l₂)
    (a : Allele l₁) (b : Allele l₂) :
    (P.recombinationNext r hr0 hr1).linkageDiseq a b = (1 - r) * P.linkageDiseq a b :=
  TwoLocusFreq.linkageDiseq_recombinationNext r hr0 hr1 P a b
example (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (P : TwoLocusFreq l₁ l₂)
    (a : Allele l₁) (b : Allele l₂) (t : ℕ) :
    ((TwoLocusFreq.recombinationNext r hr0 hr1)^[t] P).linkageDiseq a b =
      (1 - r) ^ t * P.linkageDiseq a b :=
  TwoLocusFreq.linkageDiseq_recombinationIter r hr0 hr1 P a b t
example (P : TwoLocusFreq l₁ l₂) (a : Allele l₁) (b : Allele l₂) :
    (P.recombinationNext (1 / 2) (by norm_num) (by norm_num)).linkageDiseq a b =
      P.linkageDiseq a b / 2 :=
  TwoLocusFreq.linkageDiseq_independentAssortment P a b
example {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {P : TwoLocusFreq l₁ l₂}
    {a : Allele l₁} {b : Allele l₂} (hD : P.linkageDiseq a b ≠ 0) :
    (P.recombinationNext r hr0 hr1.le).linkageDiseq a b ≠ 0 :=
  TwoLocusFreq.linkageDiseq_not_one_gen hr0 hr1 hD
example (P : TwoLocusFreq l₁ l₂) (a : Allele l₁) (b : Allele l₂) :
    let d₁ : (Allele l₁ × Allele l₂) × (Allele l₁ × Allele l₂) → ℝ :=
      fun hh => (DiploidGenotype.dose a (DiploidGenotype.mk hh.1.1 hh.2.1) : ℝ)
    let d₂ : (Allele l₁ × Allele l₂) × (Allele l₁ × Allele l₂) → ℝ :=
      fun hh => (DiploidGenotype.dose b (DiploidGenotype.mk hh.1.2 hh.2.2) : ℝ)
    let Ex₁ : ℝ := ∑ hh, d₁ hh * (P.prob hh.1 * P.prob hh.2)
    let Ex₂ : ℝ := ∑ hh, d₂ hh * (P.prob hh.1 * P.prob hh.2)
    (∑ hh, d₁ hh * d₂ hh * (P.prob hh.1 * P.prob hh.2)) - Ex₁ * Ex₂ =
      2 * P.linkageDiseq a b :=
  TwoLocusFreq.cov_dosages_twoLocusRandomUnion P a b

-- Section 3.2: Genetic Architecture, Breeding Values, Variance Decomposition & Heritability
example (x φ : ι → ℝ) : 𝔼[breedingResidual x φ] = 0 := 𝔼_breedingResidual x φ
example (x φ : ι → ℝ) : Cov[breedingResidual x φ, breedingValue x φ] = 0 :=
  Cov_breedingResidual_breedingValue x φ
example (x φ : ι → ℝ) : Cov[φ, breedingValue x φ] = Var[breedingValue x φ] :=
  Cov_self_breedingValue x φ
example (x g e : ι → ℝ) :
    regressionSlope x (g + e) = regressionSlope x g + regressionSlope x e :=
  regressionSlope_add x g e
example (x genotypicValue : ι → ℝ) :
    Var[genotypicValue] =
      Var[additiveGeneticValue x genotypicValue] +
        Var[nonAdditiveGeneticDeviation x genotypicValue] :=
  Var_genotypicValue_decomp x genotypicValue
example (phenotype genotypicValue environment : ι → ℝ)
    (h_decomp : phenotype = genotypicValue + environment) :
    Var[phenotype] = Var[genotypicValue] + Var[environment] + 2 * Cov[genotypicValue, environment] :=
  Var_phenotype_eq phenotype genotypicValue environment h_decomp
example (x phenotype genotypicValue environment : ι → ℝ)
    (h_decomp : phenotype = genotypicValue + environment)
    (h_ge : Cov[genotypicValue, environment] = 0) :
    Var[phenotype] = Var[additiveGeneticValue x genotypicValue] +
      Var[nonAdditiveGeneticDeviation x genotypicValue] + Var[environment] :=
  Var_phenotype_full_decomp x phenotype genotypicValue environment h_decomp h_ge
example (P G E GE : ι → ℝ) (h_decomp : P = G + E + GE)
    (hGE : Cov[G, E] = 0) (hG_GE : Cov[G, GE] = 0) (hE_GE : Cov[E, GE] = 0) :
    Var[P] = Var[G] + Var[E] + Var[GE] :=
  Var_phenotype_with_GxE P G E GE h_decomp hGE hG_GE hE_GE
example {κ : Type*} [Fintype κ] {x : κ → ι → ℝ} {φ : ι → ℝ} {β₁ β₂ : κ → ℝ}
    (h1 : IsNormalEquations x φ β₁) (h2 : IsNormalEquations x φ β₂) :
    generalMultiBreedingValue x φ β₁ = generalMultiBreedingValue x φ β₂ :=
  generalMultiBreedingValue_eq_of_isNormalEquations h1 h2
example {κ : Type*} [Fintype κ] (x : κ → ι → ℝ) (φ : ι → ℝ) (β : κ → ℝ) :
    Var[generalMultiBreedingValue x φ β] = ∑ j, ∑ k, β j * β k * Cov[x j, x k] :=
  Var_generalMultiBreedingValue x φ β
example {κ : Type*} [Fintype κ] {x : κ → ι → ℝ} (φ : ι → ℝ)
    (horth : ∀ j k, j ≠ k → Cov[x j, x k] = 0) :
    IsNormalEquations x φ (fun k => regressionSlope (x k) φ) :=
  isNormalEquations_of_uncorrelated φ horth
example {κ : Type*} [Fintype κ] (x : κ → ι → ℝ) (φ : ι → ℝ)
    (horth : ∀ j k, j ≠ k → Cov[x j, x k] = 0) :
    Var[multiBreedingValue x φ] = ∑ k, Var[breedingValue (x k) φ] :=
  Var_multiBreedingValue x φ horth
example {L : Loci} (z₀ : ℝ) (eff : (l : {x // x ∈ L}) → DiploidGenotype l.val → ℝ)
    (G : ι → DiploidGenotype.MultiLocus L)
    (horth : ∀ l₁ l₂, l₁ ≠ l₂ →
      Cov[fun i => eff l₁ ((G i).at l₁), fun i => eff l₂ ((G i).at l₂)] = 0) :
    Var[fun i => multiLocusTrait z₀ eff (G i)] = ∑ l, Var[fun i => eff l ((G i).at l)] :=
  Var_multiLocusTrait_of_uncorrelated z₀ eff G horth
example (ε : ℝ) (a b e : ι → ℝ) (hae : Cov[a, e] = 0) (hbe : Cov[b, e] = 0) :
    Var[fun i => a i + b i * ε + e i] =
      Var[a] + 2 * ε * Cov[a, b] + ε ^ 2 * Var[b] + Var[e] :=
  Var_reactionNorm_GxE ε a b e hae hbe
example (ε : ℝ) (a b e : ι → ℝ) (hae : Cov[a, e] = 0) (hbe : Cov[b, e] = 0) (hb0 : Var[b] = 0) :
    Var[fun i => a i + b i * ε + e i] = Var[a] + Var[e] :=
  Var_reactionNorm_of_no_GxE ε a b e hae hbe hb0
example (b : BiallelicLocus) (p p' : AlleleFreq b.locus) (m a d : ℝ) :
    let Δp := p'.freq b.alleleA - p.freq b.alleleA
    (∑ g, b.genotypicVal m a d g * hardyWeinberg p' g) -
      (∑ g, b.genotypicVal m a d g * hardyWeinberg p g) =
      2 * b.averageEffect p a d * Δp - 2 * d * Δp ^ 2 :=
  b.meanGenotypicVal_hardyWeinberg_diff p p' m a d
example (b : BiallelicLocus) (p : AlleleFreq b.locus) (m a d F₁ F₂ : ℝ) :
    b.meanGenotypicValInbred p m a d F₂ - b.meanGenotypicValInbred p m a d F₁ =
      -2 * p.freq b.alleleA * p.freq b.allelea * (F₂ - F₁) * d :=
  b.meanGenotypicValInbred_diff p m a d F₁ F₂
example (b : BiallelicLocus) (p : AlleleFreq b.locus) (m a d : ℝ)
    (g : ι → DiploidGenotype b.locus) (hHW : BiallelicLocus.RealizesDist g (hardyWeinberg p))
    (hp0 : 0 < p.freq b.alleleA) (hq0 : 0 < p.freq b.allelea) :
    let x := fun i => (DiploidGenotype.dose b.alleleA (g i) : ℝ)
    let G := fun i => b.genotypicVal m a d (g i)
    regressionSlope x G = b.averageEffect p a d ∧
      Var[additiveGeneticValue x G] =
        2 * p.freq b.alleleA * p.freq b.allelea * b.averageEffect p a d ^ 2 ∧
      Var[dominanceDeviation x G] =
        (2 * p.freq b.alleleA * p.freq b.allelea * d) ^ 2 :=
  b.falconer_variance_bridge p m a d g hHW hp0 hq0
example (genotype genotypicValue phenotype : ι → ℝ) :
    genotypicHeritability genotype genotypicValue phenotype ≤
      broadSenseHeritability genotypicValue phenotype :=
  genotypicHeritability_le_broadSenseHeritability genotype genotypicValue phenotype
example (genotype genotypicValue environment phenotype : ι → ℝ)
    (h_decomp : phenotype = genotypicValue + environment)
    (h_ge : Cov[genotype, environment] = 0) :
    heritability genotype phenotype =
      genotypicHeritability genotype genotypicValue phenotype :=
  heritability_eq_genotypicHeritability genotype genotypicValue environment phenotype h_decomp h_ge

-- Section 3.3: Price Theorem & Queller's Fundamental Theorems
example {κ : Type*} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    (W : κ → ℕ) (hW : ∃ i, W i ≠ 0) (φ : κ → ℝ) (δ : (i : κ) → Fin (W i) → ℝ) :
    (1 / ((Fintype.card κ : ℝ) * 𝔼[fun i => (W i : ℝ)])) *
        (∑ i, ∑ j : Fin (W i), (φ i + δ i j)) - 𝔼[φ]
      = priceTheorem (fun i => (W i : ℝ)) φ (fun i => 𝔼[δ i]) :=
  priceTheorem_derivation W hW φ δ

example {κ : Type*} [Fintype κ] (n z : κ → ℝ → ℝ) (r z_dot : κ → ℝ)
    (hn0_nonneg : ∀ i, 0 ≤ n i 0) (hN0_pos : 0 < ∑ i, n i 0)
    (hn : ∀ i, HasDerivAt (n i) (r i * n i 0) 0)
    (hz : ∀ i, HasDerivAt (z i) (z_dot i) 0) :
    let q : FreqDist κ := {
      prob := fun i => n i 0 / ∑ j, n j 0
      nonneg := fun i => div_nonneg (hn0_nonneg i) hN0_pos.le
      total := by rw [← Finset.sum_div, div_self hN0_pos.ne']
    }
    HasDerivAt (fun t => (∑ i, n i t * z i t) / ∑ i, n i t)
      (continuousPriceTheoremWeighted q r (fun i => z i 0) z_dot) 0 :=
  continuousPriceTheorem_weighted_derivation n z r z_dot hn0_nonneg hN0_pos hn hz

example {c : ℝ} (hc : c ≠ 0) (n z : ι → ℝ → ℝ) (r z_dot : ι → ℝ)
    (hn0 : ∀ i, n i 0 = c)
    (hn : ∀ i, HasDerivAt (n i) (r i * c) 0)
    (hz : ∀ i, HasDerivAt (z i) (z_dot i) 0) :
    HasDerivAt (fun t => (∑ i, n i t * z i t) / ∑ i, n i t)
      (continuousPriceTheorem r (fun i => z i 0) z_dot) 0 :=
  continuousPriceTheorem_derivation hc n z r z_dot hn0 hn hz

example :
    ¬ ∀ (ι : Type) [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
      (W : ι → ℕ) (φ : ι → ℝ) (δ : (i : ι) → Fin (W i) → ℝ),
      (1 / ((Fintype.card ι : ℝ) * 𝔼[fun i => (W i : ℝ)])) *
          (∑ i, ∑ j : Fin (W i), (φ i + δ i j)) - 𝔼[φ] =
        priceTheorem (fun i => (W i : ℝ)) φ (fun i => 𝔼[δ i]) :=
  priceTheorem_derivation_needs_hW

-- Robertson & Mendelian Transmission
example (w x φ δ : ι → ℝ)
    (h_trans : 𝔼[fun i => w i * δ i] = -Cov[w, breedingResidual x φ]) :
    priceTheorem w φ δ = robertsonTheorem w x φ :=
  robertsonTheorem_derivation_general w x φ δ h_trans

example (w x φ δ : ι → ℝ) (h_transmission : δ = -breedingResidual x φ) :
    priceTheorem w φ δ = robertsonTheorem w x φ :=
  robertsonTheorem_derivation w x φ δ h_transmission

example (w x φ δ : ι → ℝ) (ΔE : ℝ) (hw : 𝔼[w] ≠ 0)
    (h_transmission : δ = fun i => -breedingResidual x φ i + ΔE) :
    priceTheorem w φ δ = robertsonTheorem w x φ + ΔE :=
  robertsonTheorem_with_envChange w x φ δ ΔE hw h_transmission

example (a β : ℝ) (x φ : ι → ℝ) :
    Cov[fun i => a + β * φ i, breedingResidual x φ] = β * Var[breedingResidual x φ] :=
  Cov_linearSelection_breedingResidual a β x φ

example (a : Allele l) (g : ι → DiploidGenotype l) (z : ι → ℝ) :
    mendelianTransmission a g z = -breedingResidual (dosage a g) z :=
  mendelianTransmission_eq a g z

example (w z : ι → ℝ) (a : Allele l) (g : ι → DiploidGenotype l) :
    priceTheorem w z (mendelianTransmission a g z) = robertsonTheorem w (dosage a g) z :=
  robertsonTheorem_of_mendelian w z a g

example (g : ι → DiploidGenotype l) (z : ι → ℝ) (β : Allele l → ℝ) :
    multiMendelianTransmission g z β = -generalMultiBreedingResidual (alleleDosages g) z β :=
  multiMendelianTransmission_eq g z β

example (w z : ι → ℝ) (g : ι → DiploidGenotype l) (β : Allele l → ℝ) :
    priceTheorem w z (multiMendelianTransmission g z β) =
      robertsonTheorem_multi w (alleleDosages g) z β :=
  robertsonTheorem_multi_of_mendelian w z g β

example (w z s : ι → ℝ) (a : Allele l) (g : ι → DiploidGenotype l) :
    priceTheorem w z (shareTransmission a g z s) =
      robertsonTheorem w (dosage a g) z + (1 / 𝔼[w]) *
        (regressionSlope (dosage a g) z * 𝔼[fun i => w i * (2 * s i - dosage a g i)]) :=
  priceTheorem_gameteShare w z s a g

example {κ : Type*} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    (W : κ → ℕ) (hW : ∃ i, W i ≠ 0) (g : κ → DiploidGenotype l) (z : κ → ℝ) (a : Allele l)
    (gametes : (i : κ) → Fin (W i) → Allele l) :
    let s : κ → ℝ := fun i => 𝔼[fun j : Fin (W i) => if gametes i j = a then (1 : ℝ) else 0]
    (1 / ((Fintype.card κ : ℝ) * 𝔼[fun i => (W i : ℝ)])) *
        (∑ i, ∑ j : Fin (W i), gameteValue a g z (gametes i j)) - 𝔼[z]
      = robertsonTheorem (fun i => (W i : ℝ)) (dosage a g) z +
          (1 / 𝔼[fun i => (W i : ℝ)]) *
            (regressionSlope (dosage a g) z *
              𝔼[fun i => (W i : ℝ) * (2 * s i - dosage a g i)]) :=
  realized_gametes_price_robertson W hW g z a gametes

-- Fisher's Fundamental Theorem
example (w x : ι → ℝ) : robertsonTheorem w x w = fishersFundamentalTheorem w x :=
  fishersFundamentalTheorem_derivation w x

example {w x : ι → ℝ} (hw : 0 ≤ 𝔼[w]) : 0 ≤ fishersFundamentalTheorem w x :=
  fishersFundamentalTheorem_nonneg hw

example (w x δ : ι → ℝ) (ΔE : ℝ) (hw : 𝔼[w] ≠ 0)
    (h_transmission : δ = fun i => -breedingResidual x w i + ΔE) :
    priceTheorem w w δ = fishersFundamentalTheorem w x + ΔE :=
  fishersFundamentalTheorem_with_envChange w x δ ΔE hw h_transmission

example {κ : Type*} [Fintype κ] (w : ι → ℝ) (x : κ → ι → ℝ) (β : κ → ℝ)
    (hβ : IsNormalEquations x w β) :
    robertsonTheorem_multi w x w β = fishersFundamentalTheorem_multi w x β :=
  fishersFundamentalTheorem_multi_derivation w x β hβ

-- Breeder's Equation
example (w genotype phenotype : ι → ℝ) :
    Cov[w, breedingValue genotype phenotype] =
      heritability genotype phenotype * Cov[w, phenotype] +
        Cov[breedingResidual phenotype w, breedingValue genotype phenotype] :=
  Cov_breedingValue_eq_heritability_mul_add w genotype phenotype

example (w genotype phenotype : ι → ℝ)
    (h_unconfounded :
      Cov[breedingResidual phenotype w, breedingValue genotype phenotype] = 0) :
    robertsonTheorem w genotype phenotype = breedersEquation w genotype phenotype :=
  breedersEquation_derivation w genotype phenotype h_unconfounded

example (w genotype phenotype : ι → ℝ) (hw : 𝔼[w] ≠ 0) :
    robertsonTheorem w genotype phenotype = breedersEquation w genotype phenotype ↔
      Cov[breedingResidual phenotype w, breedingValue genotype phenotype] = 0 :=
  robertsonTheorem_eq_breedersEquation_iff w genotype phenotype hw

example (a β : ℝ) (genotype phenotype : ι → ℝ) :
    robertsonTheorem (fun i => a + β * phenotype i) genotype phenotype =
      breedersEquation (fun i => a + β * phenotype i) genotype phenotype :=
  breedersEquation_of_linearFitness a β genotype phenotype

example {κ : Type*} [Fintype κ] (w : ι → ℝ) (x : κ → ι → ℝ) (phenotype : ι → ℝ)
    (β : κ → ℝ) (hβ : IsNormalEquations x phenotype β)
    (h_unconfounded :
      Cov[breedingResidual phenotype w, generalMultiBreedingValue x phenotype β] = 0) :
    robertsonTheorem_multi w x phenotype β = breedersEquation_multi w x phenotype β :=
  breedersEquation_multi_derivation w x phenotype β hβ h_unconfounded

-- Fisher's Average Excess
example (allele : ι → AlleleClass) (w : ι → ℝ) :
    Cov[w, fun i => (AllelicScore (allele i) : ℝ)] =
      alleleFrequency allele * averageExcess allele w :=
  allelic_cov_eq_freq_mul_averageExcess allele w

example (w δ : ι → ℝ) (allele : ι → AlleleClass) (h_bias : noTransmissionBias δ) :
    priceTheorem w (fun i => (AllelicScore (allele i) : ℝ)) δ = geneSelection allele w :=
  geneSelection_derivation w δ allele h_bias

example (a : Allele l) (g : ι → DiploidGenotype l) (w δ : ι → ℝ)
    (h_bias : noTransmissionBias δ) :
    priceTheorem w (fun i => diploidAlleleShare a (g i)) δ = diploidGeneSelection a g w :=
  diploidGeneSelection_derivation a g w δ h_bias

example (a : Allele l) (G : DiploidGenotype l) :
    mendelianMean (fun b => if b = a then (1 : ℝ) else 0) G = (DiploidGenotype.dose a G : ℝ) / 2 :=
  mendelianMean_indicator a G

example (a : Allele l) (g : ι → DiploidGenotype l) (w : ι → ℝ) :
    let δ : ι → ℝ := fun i =>
      mendelianMean (fun b => if b = a then (1 : ℝ) else 0) (g i) - diploidAlleleShare a (g i)
    priceTheorem w (fun i => diploidAlleleShare a (g i)) δ = diploidGeneSelection a g w :=
  diploidGeneSelection_of_mendelian a g w

example (a : Allele l) (g : ι → DiploidGenotype l) (w s : ι → ℝ) :
    priceTheorem w (fun i => diploidAlleleShare a (g i))
        (fun i => s i - diploidAlleleShare a (g i)) =
      diploidGeneSelection a g w +
        (1 / 𝔼[w]) * 𝔼[fun i => w i * (s i - diploidAlleleShare a (g i))] :=
  diploidGeneSelection_gameteShare a g w s

-- Section 3.4: Multivariate Evolution & Stabilizing Selection
example {D : Type*} [Fintype D] (z : ι → D → ℝ) : (phenotypicMatrix z).IsSymm :=
  phenotypicMatrix_isSymm z

example {D : Type*} [Fintype D] (z : ι → D → ℝ) (v : D → ℝ) :
    dotProduct v ((phenotypicMatrix z).mulVec v) = Var[fun i => ∑ d, v d * z i d] :=
  dotProduct_mulVec_phenotypicMatrix z v

example {D : Type*} [Fintype D] (z : ι → D → ℝ) (v : D → ℝ) :
    0 ≤ dotProduct v ((phenotypicMatrix z).mulVec v) :=
  phenotypicMatrix_posSemidef z v

example {D : Type*} [Fintype D] (x : ι → ℝ) (z : ι → D → ℝ) (d₁ d₂ : D) :
    Cov[breedingResidual x (fun i => z i d₁), breedingValue x (fun i => z i d₂)] = 0 :=
  Cov_breedingResidual_breedingValue_cross x z d₁ d₂

example {D : Type*} [Fintype D] (g : ι → D → ℝ) (v : D → ℝ) :
    (geneticMatrix g).mulVec v = 0 ↔ Var[fun i => ∑ d, v d * g i d] = 0 :=
  mulVec_geneticMatrix_eq_zero_iff g v

example {D : Type*} [Fintype D] (w₀ : ℝ) (β_abs : D → ℝ) (z g : ι → D → ℝ)
    (horth : ∀ d₁ d₂, Cov[fun i => z i d₁ - g i d₁, fun i => g i d₂] = 0) (d : D) :
    let w : ι → ℝ := fun i => w₀ + ∑ k, β_abs k * z i k
    (1 / 𝔼[w]) * Cov[w, fun i => g i d] =
      ((geneticMatrix g).mulVec (fun k => β_abs k / 𝔼[w])) d :=
  multivariate_lande_response w₀ β_abs z g horth d

example {D : Type*} [Fintype D] (w : ι → ℝ) (β : D → ℝ) (z g : ι → D → ℝ)
    (B : Matrix D D ℝ)
    (hβ : (phenotypicMatrix z).mulVec β = selectionDifferentialVec w z)
    (hBP : B * phenotypicMatrix z = geneticMatrix g)
    (hres : ∀ d, Cov[w, fun i => g i d - ∑ k, B d k * z i k] = 0) (d : D) :
    (1 / 𝔼[w]) * Cov[w, fun i => g i d] = ((geneticMatrix g).mulVec β) d :=
  lande_arnold_nonlinear_response w β z g B hβ hBP hres d

example {D : Type*} [Fintype D] (w₀ : ℝ) (β_abs : D → ℝ) (x : ι → ℝ) (z : ι → D → ℝ) (d : D) :
    let w : ι → ℝ := fun i => w₀ + ∑ k, β_abs k * z i k
    let g : ι → D → ℝ := fun i d' => breedingValue x (fun j => z j d') i
    robertsonTheorem w x (fun i => z i d) =
      ((geneticMatrix g).mulVec (fun k => β_abs k / 𝔼[w])) d :=
  robertsonTheorem_multivariate_lande w₀ β_abs x z d

example {D : Type*} [Fintype D] (g : ι → D → ℝ) (β : D → ℝ) :
    0 ≤ dotProduct β ((geneticMatrix g).mulVec β) :=
  selection_dot_response_nonneg g β

example (d : Fin 2) :
    (fun i => pleiotropicBreedingValues i d) =
      breedingValue pleiotropicDosage (fun i => pleiotropicPhenotypes i d) :=
  pleiotropicBreedingValues_eq_breedingValue d

example (w₀ : ℝ) (hw₀ : 0 < w₀) :
    (∀ d, robertsonTheorem
        (fun i => w₀ + ∑ k, (![1, 1] : Fin 2 → ℝ) k * pleiotropicPhenotypes i k)
        pleiotropicDosage (fun i => pleiotropicPhenotypes i d) = 0) ∧
      robertsonTheorem
        (fun i => w₀ + ∑ k, (![1, 2] : Fin 2 → ℝ) k * pleiotropicPhenotypes i k)
        pleiotropicDosage (fun i => pleiotropicPhenotypes i 0) < 0 :=
  tradeOff_lande_response w₀ hw₀

example (wmax γ θ : ℝ) (z : ι → ℝ) :
    𝔼[quadraticFitness wmax γ θ z] = meanQuadraticFitness wmax γ θ Var[z] 𝔼[z] :=
  𝔼_quadraticFitness wmax γ θ z

example (wmax γ θ P m : ℝ) :
    HasDerivAt (meanQuadraticFitness wmax γ θ P) (γ * (θ - m)) m :=
  hasDerivAt_meanQuadraticFitness wmax γ θ P m

example (wmax γ θ : ℝ) (z : ι → ℝ) :
    Cov[quadraticFitness wmax γ θ z, z] =
      γ * Var[z] * (θ - 𝔼[z]) - γ / 2 * thirdCentralMoment z :=
  Cov_quadraticFitness wmax γ θ z

example (wmax γ θ : ℝ) (z : ι → ℝ) (hsym : thirdCentralMoment z = 0)
    (hVar : Var[z] ≠ 0) (hW : 0 < 𝔼[quadraticFitness wmax γ θ z]) :
    HasDerivAt (fun m => Real.log (meanQuadraticFitness wmax γ θ Var[z] m))
      (selectionDifferential (quadraticFitness wmax γ θ z) z / Var[z]) 𝔼[z] :=
  hasDerivAt_log_meanQuadraticFitness wmax γ θ z hsym hVar hW

example (wmax γ θ : ℝ) (genotype z : ι → ℝ) (hsym : thirdCentralMoment z = 0) :
    breedersEquation (quadraticFitness wmax γ θ z) genotype z =
      Var[breedingValue genotype z] * (γ * (θ - 𝔼[z]) / 𝔼[quadraticFitness wmax γ θ z]) :=
  breedersEquation_quadraticFitness wmax γ θ genotype z hsym

example (wmax γ θ : ℝ) (genotype z : ι → ℝ)
    (hmixed : Cov[fun i => (z i - 𝔼[z]) ^ 2, breedingValue genotype z] = 0) :
    robertsonTheorem (quadraticFitness wmax γ θ z) genotype z =
      Var[breedingValue genotype z] * (γ * (θ - 𝔼[z]) / 𝔼[quadraticFitness wmax γ θ z]) :=
  robertsonTheorem_quadraticFitness wmax γ θ genotype z hmixed

example (rmax γ θ : ℝ) (z : ι → ℝ) (hsym : thirdCentralMoment z = 0) :
    continuousPriceTheorem (quadraticFitness rmax γ θ z) z 0 = γ * Var[z] * (θ - 𝔼[z]) :=
  continuousPriceTheorem_quadraticFitness rmax γ θ z hsym

example {w : ι → ℝ} (hW : 𝔼[w] ≠ 0) (z : ι → ℝ) :
    selectedVariance w z - Var[z] =
      Cov[w, fun i => (z i - 𝔼[z]) ^ 2] / 𝔼[w] - selectionDifferential w z ^ 2 :=
  selectedVariance_sub_Var hW z

example {wmax γ θ : ℝ} {z : ι → ℝ} (hsym : thirdCentralMoment z = 0)
    (hW : 0 < 𝔼[quadraticFitness wmax γ θ z]) :
    selectedVariance (quadraticFitness wmax γ θ z) z - Var[z] =
      -(γ / 2 * Var[fun i => (z i - 𝔼[z]) ^ 2]) / 𝔼[quadraticFitness wmax γ θ z] -
        selectionDifferential (quadraticFitness wmax γ θ z) z ^ 2 :=
  selectedVariance_quadraticFitness_sub_Var hsym hW

example {wmax γ θ : ℝ} (hγ : 0 ≤ γ) {z : ι → ℝ} (hsym : thirdCentralMoment z = 0)
    (hW : 0 < 𝔼[quadraticFitness wmax γ θ z]) :
    selectedVariance (quadraticFitness wmax γ θ z) z ≤ Var[z] :=
  selectedVariance_quadraticFitness_le_Var hγ hsym hW

end PaperSignatures
