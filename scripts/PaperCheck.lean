import GELL

/-!
# Paper signature verification

Type-checks every definition and theorem signature quoted in *Growing a Library for Theories &
Theorems of Biodiversity* against the compiled `GELL` library. Any rename or signature drift
breaks this script immediately.

Run from the project folder with `lake env lean scripts/PaperCheck.lean`.
-/

section PaperSignatures

variable {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
variable {l : Locus}

-- Section 2: Proofs
example (p : AlleleFreq l) : ∃ a, 0 < p.freq a := p.exists_pos

-- Section 3.1: Quantitative Genetics Concepts (`BreedingValue.lean`)
example (x φ : ι → ℝ) : 𝔼[breedingResidual x φ] = 0 := 𝔼_breedingResidual x φ
example (x φ : ι → ℝ) : Cov[breedingResidual x φ, breedingValue x φ] = 0 :=
  Cov_breedingResidual_breedingValue x φ
example (x φ : ι → ℝ) : Cov[φ, breedingValue x φ] = Var[breedingValue x φ] :=
  Cov_self_breedingValue x φ

-- Section 3.2: Deriving the Price Theorem (`PriceTheorem.lean`)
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

-- Section 3.3.1: Robertson's Theorem & Mendelian Transmission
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

example {κ : Type*} [Fintype κ] (w : ι → ℝ) (x : κ → ι → ℝ) (φ δ : ι → ℝ) (β : κ → ℝ)
    (h_transmission : δ = -generalMultiBreedingResidual x φ β) :
    priceTheorem w φ δ = robertsonTheorem_multi w x φ β :=
  robertsonTheorem_multi_derivation w x φ δ β h_transmission

-- Section 3.3.2: Fisher's Fundamental Theorem (`Fisher.lean`)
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

-- Section 3.3.3: Breeder's Equation (`BreedersEquation.lean`)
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

-- Section 3.3.4: Average Excess (`GeneSelection.lean`)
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

end PaperSignatures
