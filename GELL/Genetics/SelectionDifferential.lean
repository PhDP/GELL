module

public import GELL.Mathematics.Frequencies

@[expose] public section

/-!
# Selection differential

The phenotypic selection differential `S = Cov[w, φ] / E[w]` is the within-generation shift in
mean phenotype due to selection: the mean among selected parents, each counted in proportion to
its fitness, is the mean of the population plus `S` (`selectedMean_eq`). It depends on relative
fitness only (`selectionDifferential_const_mul`). The variance among selected parents
(`selectedVariance`) changes by `Cov[w, (z - z̄)²] / W̄ - S²` (`selectedVariance_sub_Var`; Lande &
Arnold 1983). Both are the mean and the variance of a parent drawn with a probability
proportional to its fitness (`expect_normalize_eq_selectedMean`,
`var_normalize_eq_selectedVariance`).

## References

* Lande, R. & Arnold, S. J. (1983). The measurement of selection on correlated characters.
  *Evolution* 37, 1210–1226.
* Rice, S. H. (2004). *Evolutionary Theory: Mathematical and Conceptual Foundations*. Sinauer.
-/

variable {ι : Type*} [Fintype ι]

/-- The (phenotypic) selection differential: the covariance between fitness and phenotype,
    normalized by mean fitness. Returns `0` when `E[w] = 0`, that is, when the population leaves
    no descendants (Lean's `1 / 0 = 0`; a junk value). -/
noncomputable def selectionDifferential (w φ : ι → ℝ) : ℝ :=
  (1 / 𝔼[w]) * Cov[w, φ]

/-- Selection depends on relative fitness only: multiplying every fitness by the same `k ≠ 0`
    leaves the selection differential unchanged. -/
theorem selectionDifferential_const_mul {k : ℝ} (hk : k ≠ 0) (w φ : ι → ℝ) :
    selectionDifferential (fun i => k * w i) φ = selectionDifferential w φ := by
  unfold selectionDifferential
  rw [𝔼_const_mul, Cov_const_mul_left]
  rcases eq_or_ne 𝔼[w] 0 with h | h
  · simp [h]
  · field_simp

/-! ## The mean and the variance among selected parents -/

/-- The mean of a trait among selected parents, each counted in proportion to its fitness. -/
noncomputable def selectedMean (w z : ι → ℝ) : ℝ := 𝔼[fun i => w i * z i] / 𝔼[w]

/-- **What the selection differential measures**: selection moves the mean of a trait by `S`. -/
theorem selectedMean_eq {w : ι → ℝ} (hW : 𝔼[w] ≠ 0) (z : ι → ℝ) :
    selectedMean w z = 𝔼[z] + selectionDifferential w z := by
  rw [selectedMean, selectionDifferential, Cov_eq_sub]
  field_simp
  ring

/-- The mean among selected parents as a ratio of sums over the parents. -/
theorem selectedMean_eq_sum [Nonempty ι] (w z : ι → ℝ) :
    selectedMean w z = (∑ i, w i * z i) / ∑ i, w i := by
  rw [selectedMean, 𝔼_eq_sum, 𝔼_eq_sum,
    div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Phenotypic variance among selected parents, each counted in proportion to its fitness: the mean
    squared deviation from the mean among selected parents (biologically requires `0 ≤ w i` and
    `0 < E[w]`). -/
noncomputable def selectedVariance (w z : ι → ℝ) : ℝ :=
  𝔼[fun i => w i * (z i - selectedMean w z) ^ 2] / 𝔼[w]

/-- General variance change under selection: `Cov[w, (z - z̄)²] / W̄ - S²`
    (Lande & Arnold 1983; Rice 2004). -/
theorem selectedVariance_sub_Var {w : ι → ℝ} (hW : 𝔼[w] ≠ 0) (z : ι → ℝ) :
    selectedVariance w z - Var[z] =
      Cov[w, fun i => (z i - 𝔼[z]) ^ 2] / 𝔼[w] - selectionDifferential w z ^ 2 := by
  obtain ⟨S, hSdef⟩ : ∃ S, S = selectionDifferential w z := ⟨_, rfl⟩
  have hS : Cov[w, z] = 𝔼[w] * S := by
    rw [hSdef, selectionDifferential]; field_simp
  have hexp : (fun i => w i * (z i - (𝔼[z] + S)) ^ 2) =
      fun i => w i * (z i - 𝔼[z]) ^ 2 + (-2 * S) * (w i * (z i - 𝔼[z])) + S ^ 2 * w i := by
    funext i; ring
  have hcov1 : 𝔼[fun i => w i * (z i - 𝔼[z]) ^ 2] =
      Cov[w, fun i => (z i - 𝔼[z]) ^ 2] + 𝔼[w] * Var[z] := by
    rw [Cov_eq_sub, Var]; ring
  have hcov2 : 𝔼[fun i => w i * (z i - 𝔼[z])] = Cov[w, z] := by
    rw [← Cov_sub_const_right w z 𝔼[z], Cov_eq_sub, 𝔼_sub_self, mul_zero, sub_zero]
  rw [selectedVariance, selectedMean_eq hW, ← hSdef, hexp, 𝔼_add', 𝔼_add', 𝔼_const_mul,
    𝔼_const_mul, hcov1, hcov2, hS]
  field_simp
  ring

/-- The mean among selected parents is the mean of a parent drawn with a probability proportional
    to its fitness. -/
theorem expect_normalize_eq_selectedMean {w : ι → ℝ} (h0 : ∀ i, 0 ≤ w i) (hW : ∑ i, w i ≠ 0)
    (z : ι → ℝ) : (FreqDist.normalize w h0 hW).expect z = selectedMean w z := by
  have : Nonempty ι := not_isEmpty_iff.mp fun _ => hW (Finset.sum_of_isEmpty _)
  rw [FreqDist.expect_normalize, selectedMean_eq_sum]

/-- The variance among selected parents is the variance of the trait when each individual is
    drawn with a probability proportional to its fitness. -/
theorem var_normalize_eq_selectedVariance {w : ι → ℝ} (h0 : ∀ i, 0 ≤ w i) (hW : ∑ i, w i ≠ 0)
    (z : ι → ℝ) : (FreqDist.normalize w h0 hW).var z = selectedVariance w z :=
  (expect_normalize_eq_selectedMean h0 hW fun i =>
    (z i - (FreqDist.normalize w h0 hW).expect z) ^ 2).trans <| by
      rw [expect_normalize_eq_selectedMean h0 hW z]
      rfl
