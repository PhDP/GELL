module

public import GELL.Genetics.Quantitative.Robertson

@[expose] public section

/-!
# Fisher's fundamental theorem of natural selection

Partial change in mean fitness due to natural selection, `Var[g_w] / W̄`, derived from Robertson's
theorem applied to fitness itself (Fisher 1930; Queller 2017).

## References

* Fisher, R. A. (1930). *The Genetical Theory of Natural Selection*. Clarendon Press.
* Price, G. R. (1972). Fisher's 'fundamental theorem' made clear. *Ann. Hum. Genet.* 36, 129–140.
* Queller, D. C. (2017). Fundamental theorems of evolution. *Am. Nat.* 189, 345–353.
-/

variable {ι : Type*} [Fintype ι]

/-- Fisher's fundamental theorem: `(1 / E[w]) * Var[breedingValue x w]`. -/
noncomputable def fishersFundamentalTheorem (w x : ι → ℝ) : ℝ :=
  (1 / 𝔼[w]) * Var[breedingValue x w]

/-- Derivation of Fisher's fundamental theorem from `robertsonTheorem`
    (Queller 2017). -/
theorem fishersFundamentalTheorem_derivation (w x : ι → ℝ) :
    robertsonTheorem w x w = fishersFundamentalTheorem w x := by
  unfold robertsonTheorem fishersFundamentalTheorem
  rw [Cov_self_breedingValue]

/-- For `0 ≤ E[w]`, the selection component of fitness change is non-negative (biologically
    `0 < E[w]`; at `E[w] = 0` this reduces to `0 ≤ 0` via Lean's `1 / 0 = 0`). -/
theorem fishersFundamentalTheorem_nonneg {w x : ι → ℝ} (hw : 0 ≤ 𝔼[w]) :
    0 ≤ fishersFundamentalTheorem w x :=
  mul_nonneg (one_div_nonneg.mpr hw) (Var_nonneg _)

/-- Price's partial-change reading of Fisher: if the environment shifts uniformly by
    `ΔE` between generations, the total change in mean fitness is the selective
    change `fishersFundamentalTheorem w x ≥ 0` plus `ΔE`, which can be negative
    (Price 1972). -/
theorem fishersFundamentalTheorem_with_envChange (w x δ : ι → ℝ) (ΔE : ℝ)
    (hw : 𝔼[w] ≠ 0)
    (h_transmission : δ = fun i => -breedingResidual x w i + ΔE) :
    priceTheorem w w δ = fishersFundamentalTheorem w x + ΔE := by
  rw [robertsonTheorem_with_envChange w x w δ ΔE hw h_transmission,
    fishersFundamentalTheorem_derivation]

/-! ## Multi-predictor Fisher's fundamental theorem -/

section MultiPredictor

variable {κ : Type*} [Fintype κ]

/-- Fisher's fundamental theorem with the breeding value in fitness on several predictors: the
    additive genetic variance over any loci and alleles, in linkage disequilibrium or not. -/
noncomputable def fishersFundamentalTheoremMulti (w : ι → ℝ) (x : κ → ι → ℝ) : ℝ :=
  (1 / 𝔼[w]) * Var[jointBreedingValue x w]

/-- Derivation of multi-predictor Fisher's fundamental theorem from `robertsonTheoremMulti`. -/
theorem fishersFundamentalTheoremMulti_derivation (w : ι → ℝ) (x : κ → ι → ℝ) :
    robertsonTheoremMulti w x w = fishersFundamentalTheoremMulti w x := by
  rw [robertsonTheoremMulti, fishersFundamentalTheoremMulti, Cov_self_jointBreedingValue]

/-- For `0 ≤ E[w]`, multi-predictor selective fitness change is non-negative. -/
theorem fishersFundamentalTheoremMulti_nonneg {w : ι → ℝ} {x : κ → ι → ℝ} (hw : 0 ≤ 𝔼[w]) :
    0 ≤ fishersFundamentalTheoremMulti w x :=
  mul_nonneg (one_div_nonneg.mpr hw) (Var_nonneg _)

/-- Fisher's fundamental theorem on one predictor is the multi-predictor theorem on a family with
    that single predictor. -/
theorem fishersFundamentalTheorem_eq_fishersFundamentalTheoremMulti (w x : ι → ℝ) :
    fishersFundamentalTheorem w x = fishersFundamentalTheoremMulti w (fun _ : Unit => x) := by
  rw [fishersFundamentalTheorem, fishersFundamentalTheoremMulti,
    breedingValue_eq_jointBreedingValue]

end MultiPredictor
