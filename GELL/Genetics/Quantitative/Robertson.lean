module

public import GELL.Genetics.Quantitative.PriceTheorem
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

variable {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

/-- Robertson's phenotype-selection formula: `(1 / E[w]) * Cov[w, g]`.
    Algebraically valid for any `w : ι → ℝ` (collapsing to `0 = 0` in the derivations below when
    `E[w] = 0`); biologically, Wrightian fitness satisfies `0 ≤ w i` and `0 < E[w]`. -/
noncomputable def robertsonTheorem (w x φ : ι → ℝ) : ℝ :=
  (1 / 𝔼[w]) * Cov[w, breedingValue x φ]

omit [Nonempty ι] in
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
    priceTheorem w φ δ = robertsonTheorem w x φ := by
  refine robertsonTheorem_derivation_general w x φ δ ?_
  have h_eq : (fun i => w i * δ i) = fun i => -(w i * breedingResidual x φ i) := by
    funext i; simp [h_transmission]
  rw [h_eq, 𝔼_neg', Cov_eq_sub, 𝔼_breedingResidual, mul_zero, sub_zero]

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

/-- Robertson's phenotype-selection formula for a multiple-regression breeding value `A`
    (spanning arbitrary loci and alleles, including under linkage disequilibrium). Defined
    algebraically for any weights `β`; with `IsNormalEquations x φ β`, `A` is the least-squares
    breeding value. -/
noncomputable def robertsonTheorem_multi (w : ι → ℝ) (x : κ → ι → ℝ) (φ : ι → ℝ)
    (β : κ → ℝ) : ℝ :=
  (1 / 𝔼[w]) * Cov[w, generalMultiBreedingValue x φ β]

/-- Derivation of the multi-predictor Robertson theorem from the Price theorem when only the
    linear genetic predictor is transmitted (`δ = -generalMultiBreedingResidual x φ β`). Holds
    for any `β`, and gives the breeding-value covariance when `IsNormalEquations x φ β`. -/
theorem robertsonTheorem_multi_derivation (w : ι → ℝ) (x : κ → ι → ℝ) (φ δ : ι → ℝ)
    (β : κ → ℝ) (h_transmission : δ = -generalMultiBreedingResidual x φ β) :
    priceTheorem w φ δ = robertsonTheorem_multi w x φ β := by
  have hCov : Cov[w, φ] =
      Cov[w, generalMultiBreedingValue x φ β] + Cov[w, generalMultiBreedingResidual x φ β] := by
    have hsplit : generalMultiBreedingValue x φ β + generalMultiBreedingResidual x φ β = φ :=
      add_sub_cancel _ _
    conv_lhs => rw [← hsplit]
    exact Cov_add_right w _ _
  have hwδ : 𝔼[fun i => w i * δ i] = -Cov[w, generalMultiBreedingResidual x φ β] := by
    have h_eq : (fun i => w i * δ i) =
        fun i => -(w i * generalMultiBreedingResidual x φ β i) := by
      funext i; simp [h_transmission]
    rw [h_eq, 𝔼_neg', Cov_eq_sub, 𝔼_generalMultiBreedingResidual, mul_zero, sub_zero]
  unfold priceTheorem robertsonTheorem_multi
  rw [hCov, hwδ]
  ring

end MultiPredictor
