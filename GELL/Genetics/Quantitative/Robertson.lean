module

public import GELL.Genetics.PriceTheorem
public import GELL.Genetics.Quantitative.BreedingValue

@[expose] public section

/-!
# Robertson's secondary theorem of natural selection

Response to selection equals the covariance between relative fitness and breeding value,
`Δφ̄ = Cov[w, g] / W̄` (Robertson 1966, 1968; Queller 2017). Because selection on the residual
`Cov[w, e]` cancels with its non-transmission `E[w (-e)] = -Cov[w, e]`, this holds without
assuming `Cov[w, e] = 0`.

## References

* Queller, D. C. (2017). Fundamental theorems of evolution. *Am. Nat.* 189, 345–353.
* Robertson, A. (1966). A mathematical model of the culling process in dairy cattle.
  *Anim. Prod.* 8, 95–108.
* Robertson, A. (1968). The spectrum of genetic variation. In *Population Biology and Evolution*
  (ed. R. C. Lewontin), Syracuse University Press, pp. 5–16.
-/

variable {ι : Type*} [Fintype ι]

/-- Robertson's phenotype-selection formula: `(1 / E[w]) * Cov[w, g]`.
    Algebraically valid for any `w : ι → ℝ` (collapsing to `0 = 0` in the derivations below when
    `E[w] = 0`); biologically, Wrightian fitness satisfies `0 ≤ w i` and `0 < E[w]`. -/
noncomputable def robertsonTheorem (w x φ : ι → ℝ) : ℝ :=
  (1 / 𝔼[w]) * Cov[w, breedingValue x φ]

/-- **Robertson's theorem for any transmitted part.** When a part `A` of the trait is
    transmitted and the rest is not (`δ = -(φ - A)`), and the rest has mean zero, the Price
    theorem is `Cov[w, A] / E[w]`. Breeding values on one or on several predictors are two such
    parts. -/
theorem priceTheorem_eq_cov_of_transmitted (w φ A δ : ι → ℝ) (hmean : 𝔼[φ - A] = 0)
    (h_transmission : δ = -(φ - A)) :
    priceTheorem w φ δ = (1 / 𝔼[w]) * Cov[w, A] := by
  have hCov : Cov[w, φ] = Cov[w, A] + Cov[w, φ - A] := by
    conv_lhs => rw [← add_sub_cancel A φ]
    exact Cov_add_right w _ _
  have hwδ : 𝔼[fun i => w i * δ i] = -Cov[w, φ - A] := by
    have h_eq : (fun i => w i * δ i) = fun i => -(w i * (φ - A) i) := by
      funext i
      rw [h_transmission]
      simp only [Pi.neg_apply, Pi.sub_apply]
      ring
    rw [h_eq, 𝔼_neg', Cov_eq_sub, hmean, mul_zero, sub_zero]
  unfold priceTheorem
  rw [hCov, hwδ]
  ring

/-- Derivation from the Price theorem when transmission bias cancels selection on the
    residual (`E[wδ] = -Cov[w, e]`). -/
theorem robertsonTheorem_derivation_general (w x φ δ : ι → ℝ)
    (h_trans : 𝔼[fun i => w i * δ i] = -Cov[w, breedingResidual x φ]) :
    priceTheorem w φ δ = robertsonTheorem w x φ := by
  have hCov : Cov[w, φ] =
      Cov[w, breedingValue x φ] + Cov[w, breedingResidual x φ] := by
    conv_lhs => rw [← breedingValue_add_breedingResidual x φ]
    exact Cov_add_right w _ _
  unfold priceTheorem robertsonTheorem
  rw [hCov, h_trans]
  ring

/-- Derivation from the Price theorem when only the breeding value is transmitted
    (`δ = -breedingResidual x φ`), without assuming `Cov[w, e] = 0`. -/
theorem robertsonTheorem_derivation (w x φ δ : ι → ℝ)
    -- Only the additive part gets transmitted:
    (h_transmission : δ = -breedingResidual x φ) :
    priceTheorem w φ δ = robertsonTheorem w x φ :=
  priceTheorem_eq_cov_of_transmitted w φ (breedingValue x φ) δ (𝔼_breedingResidual x φ)
    h_transmission

/-- Robertson's equation with a uniform environmental shift `ΔE` between
    generations. -/
theorem robertsonTheorem_with_envChange (w x φ δ : ι → ℝ) (ΔE : ℝ) (hw : 𝔼[w] ≠ 0)
    (h_transmission : δ = fun i => -breedingResidual x φ i + ΔE) :
    priceTheorem w φ δ = robertsonTheorem w x φ + ΔE := by
  have hCov : Cov[w, φ] =
      Cov[w, breedingValue x φ] + Cov[w, breedingResidual x φ] := by
    conv_lhs => rw [← breedingValue_add_breedingResidual x φ]
    exact Cov_add_right w _ _
  have hwδ : 𝔼[fun i => w i * δ i] = -Cov[w, breedingResidual x φ] + ΔE * 𝔼[w] := by
    have hsplit : (fun i => w i * δ i) =
        fun i => -(w i * breedingResidual x φ i) + ΔE * w i := by
      funext i; rw [h_transmission]; ring
    rw [hsplit, 𝔼_add', 𝔼_neg', 𝔼_const_mul, Cov_eq_sub, 𝔼_breedingResidual, mul_zero,
      sub_zero]
  unfold priceTheorem robertsonTheorem
  rw [hCov, hwδ]
  field_simp [hw]
  ring

/-- Under linear phenotypic selection `w = a + β φ`, `Cov[w, e] = β Var[e]`, showing
    why `Cov[w, e] = 0` fails under ordinary selection. -/
theorem Cov_linearSelection_breedingResidual (a β : ℝ) (x φ : ι → ℝ) :
    Cov[fun i => a + β * φ i, breedingResidual x φ] =
      β * Var[breedingResidual x φ] := by
  rw [Cov_affine_left]
  conv_lhs => arg 2; arg 1; rw [← breedingValue_add_breedingResidual x φ]
  rw [Cov_add_left, Cov_comm (breedingValue x φ), Cov_breedingResidual_breedingValue,
    zero_add, Cov_self]

/-- Without additive genetic variance (`Var[g] = 0`), Robertson's formula predicts no response
    to selection. The mean can still change through transmission, for example an environmental
    shift (`robertsonTheorem_with_envChange`) or meiotic drive (`priceTheorem_gameteShare`). -/
theorem robertsonTheorem_eq_zero_of_Var_breedingValue_eq_zero (w x φ : ι → ℝ)
    (h : Var[breedingValue x φ] = 0) : robertsonTheorem w x φ = 0 := by
  rw [robertsonTheorem, Cov_eq_zero_of_Var_eq_zero w h, mul_zero]

/-! ## Multi-predictor Robertson theorem -/

section MultiPredictor

variable {κ : Type*} [Fintype κ]

/-- Robertson's phenotype-selection formula with the breeding value on several predictors, which
    can span any loci and alleles, in linkage disequilibrium or not. -/
noncomputable def robertsonTheoremMulti (w : ι → ℝ) (x : κ → ι → ℝ) (φ : ι → ℝ) : ℝ :=
  (1 / 𝔼[w]) * Cov[w, jointBreedingValue x φ]

/-- Derivation from the Price theorem when only the breeding value on the predictors is
    transmitted (`δ = -jointBreedingResidual x φ`). -/
theorem robertsonTheoremMulti_derivation (w : ι → ℝ) (x : κ → ι → ℝ) (φ δ : ι → ℝ)
    (h_transmission : δ = -jointBreedingResidual x φ) :
    priceTheorem w φ δ = robertsonTheoremMulti w x φ :=
  priceTheorem_eq_cov_of_transmitted w φ (jointBreedingValue x φ) δ
    (𝔼_multipleRegressionResidual x φ) h_transmission

/-- Robertson's theorem on one predictor is the multi-predictor theorem on a family with that
    single predictor. -/
theorem robertsonTheorem_eq_robertsonTheoremMulti (w x φ : ι → ℝ) :
    robertsonTheorem w x φ = robertsonTheoremMulti w (fun _ : Unit => x) φ := by
  rw [robertsonTheorem, robertsonTheoremMulti, breedingValue_eq_jointBreedingValue]

end MultiPredictor
