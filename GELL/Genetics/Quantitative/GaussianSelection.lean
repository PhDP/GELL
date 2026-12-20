module

public import Mathlib.Algebra.Order.Chebyshev
public import GELL.Genetics.Quantitative.Development

@[expose] public section

/-!
# Gaussian selection on vectors of traits

Selection that falls with the mismatch between a trait vector and an optimum that depends on the
environment: `mismatch = ∑_d (z_d - θ_d(a))² / 2ω_d²`, each trait weighted by its tolerance `ω_d`.
Gaussian viability is `exp(-mismatch)` (Lande 1976), for any number of traits.

**Plasticity and tolerance.** A linear reaction norm `z(a) = b + B a` around an optimum
`θ(a) = θ₀ + Θ a` that moves linearly with the environment (Chevin et al. 2010) deviates from it by
the error of its intercept, `b - θ₀`, and of its plasticity, `B - Θ`. The conditions in which its
mismatch stays below a threshold widen when plasticity tracks the optimum more closely, and
perfect tracking tolerates every condition or none.

**Populations.** The mean mismatch of a population is that of its mean deviation from the optimum
plus the variances of its deviations (the diagonal of `P`). Mean Gaussian viability is at least
`exp(-mean mismatch)` (Jensen's inequality), and below `1` unless every individual sits at its
optimum. Far from the optimum, variance can raise mean fitness above replacement.

**Variability of the environment.** Variation in the conditions individuals experience adds
`(B - Θ) P_a (B - Θ)ᵀ` to the deviations. Multiplying the standard deviations of the conditions
by `t` adds `t²` times a non-negative cost to the mean mismatch, a cost that vanishes when
plasticity tracks the optimum (`B = Θ`).

**Selection.** Viability selection never increases the mean mismatch, whatever the correlations
among traits.

## References

* Chevin, L.-M., Lande, R. & Mace, G. M. (2010). Adaptation, plasticity, and extinction in a
  changing environment: towards a predictive theory. *PLoS Biol.* 8, e1000357.
* Lande, R. (1976). Natural selection and random genetic drift in phenotypic evolution.
  *Evolution* 30, 314–334.
-/

open Matrix

variable {D K A : Type*}

/-! ## Mismatch and Gaussian viability -/

section Gaussian

variable [Fintype D]

/-- Mismatch between a trait vector `z` and the optimum `θ a` in abiotic conditions `a`, each trait
    weighted by its tolerance `ω d`: `∑_d (z_d - θ_d(a))² / 2ω_d²`. -/
noncomputable def mismatch (ω : D → ℝ) (θ : A → D → ℝ) (z : D → ℝ) (a : A) : ℝ :=
  ∑ d, (z d - θ a d) ^ 2 / (2 * ω d ^ 2)

theorem mismatch_nonneg (ω : D → ℝ) (θ : A → D → ℝ) (z : D → ℝ) (a : A) :
    0 ≤ mismatch ω θ z a :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- Gaussian viability around an optimum that depends on the abiotic conditions (Lande 1976), for
    any number of traits: `exp(-mismatch)`. -/
noncomputable def gaussianViability (ω : D → ℝ) (θ : A → D → ℝ) (z : D → ℝ) (a : A) : ℝ :=
  Real.exp (-mismatch ω θ z a)

theorem gaussianViability_pos (ω : D → ℝ) (θ : A → D → ℝ) (z : D → ℝ) (a : A) :
    0 < gaussianViability ω θ z a :=
  Real.exp_pos _

theorem gaussianViability_le_one (ω : D → ℝ) (θ : A → D → ℝ) (z : D → ℝ) (a : A) :
    gaussianViability ω θ z a ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mismatch_nonneg ω θ z a))

omit [Fintype D] in
theorem one_le_exp_neg_mul_iff {f₀ : ℝ} (hf₀ : 0 < f₀) (m : ℝ) :
    1 ≤ Real.exp (-m) * f₀ ↔ m ≤ Real.log f₀ := by
  rw [← Real.exp_log hf₀, ← Real.exp_add, Real.one_le_exp_iff, Real.log_exp, neg_add_eq_sub,
    sub_nonneg]

end Gaussian

/-! ## Plasticity and tolerance -/

section ReactionNorm

variable [Fintype K]

/-- An individual following a linear reaction norm deviates from a linearly moving optimum by the
    error of its intercept, `b - θ₀`, and the error of its plasticity, `B - Θ`. -/
theorem linearReactionNorm_sub_optimum (b θ₀ : D → ℝ) (B Θ : Matrix D K ℝ) (a : K → ℝ) :
    linearReactionNorm b B a - (θ₀ + Θ *ᵥ a) = linearReactionNorm (b - θ₀) (B - Θ) a := by
  simp only [linearReactionNorm, sub_mulVec]
  abel

variable [Fintype D]

/-- The conditions `a : K → ℝ` in which a linear reaction norm `z(a) = b + B a` keeps its mismatch
    with an optimum `θ(a) = θ₀ + Θ a` that moves linearly with the conditions (Chevin et al. 2010)
    at most `c`. Under Gaussian viability and fecundity `f₀`, the conditions in which it replaces
    itself are those with `c = ln f₀`. -/
def reactionNormTolerance (ω θ₀ : D → ℝ) (Θ : Matrix D K ℝ) (c : ℝ) (b : D → ℝ)
    (B : Matrix D K ℝ) : Set (K → ℝ) :=
  {a | mismatch ω (fun a => θ₀ + Θ.mulVec a) (linearReactionNorm b B a) a ≤ c}

/-- The mismatch of a linear reaction norm depends on the error of its intercept and of its
    plasticity. -/
theorem mismatch_reactionNorm (ω θ₀ : D → ℝ) (Θ : Matrix D K ℝ) (b : D → ℝ) (B : Matrix D K ℝ)
    (a : K → ℝ) :
    mismatch ω (fun a => θ₀ + Θ.mulVec a) (linearReactionNorm b B a) a =
      ∑ d, ((b - θ₀) d + ((B - Θ).mulVec a) d) ^ 2 / (2 * ω d ^ 2) := by
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [sub_mulVec]
  simp only [linearReactionNorm, Pi.add_apply, Pi.sub_apply]
  ring

/-- Plasticity that tracks the optimum more closely widens the tolerance: for a genome at the
    optimum in the reference conditions (`b = θ₀`), shrinking the error of the plasticity `B - Θ`
    by any factor `|t| ≤ 1` can only enlarge the set of tolerated conditions. -/
theorem reactionNormTolerance_subset_of_closer_plasticity (ω θ₀ : D → ℝ) (Θ : Matrix D K ℝ) (c : ℝ)
    (B : Matrix D K ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    reactionNormTolerance ω θ₀ Θ c θ₀ B ⊆ reactionNormTolerance ω θ₀ Θ c θ₀ (Θ + t • (B - Θ)) :=
  fun a ha => by
  simp only [reactionNormTolerance, Set.mem_ofPred_eq, mismatch_reactionNorm, sub_self,
    add_sub_cancel_left, smul_mulVec, Pi.zero_apply, zero_add, Pi.smul_apply,
    smul_eq_mul] at ha ⊢
  refine le_trans (Finset.sum_le_sum fun d _ => ?_) ha
  have ht2 : t ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg t) ht
  rw [mul_pow]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (sq_nonneg _) ht2) (by positivity)

/-- With perfect plasticity, a slope that tracks the optimum's (`B = Θ`), every condition is
    tolerated or none is. -/
theorem reactionNormTolerance_perfect_plasticity (ω θ₀ : D → ℝ) (Θ : Matrix D K ℝ) (c : ℝ)
    (b : D → ℝ) :
    reactionNormTolerance ω θ₀ Θ c b Θ =
      if ∑ d, (b d - θ₀ d) ^ 2 / (2 * ω d ^ 2) ≤ c then Set.univ else ∅ := by
  ext a
  simp only [reactionNormTolerance, Set.mem_ofPred_eq, mismatch_reactionNorm, sub_self, zero_mulVec,
    Pi.zero_apply, add_zero, Pi.sub_apply]
  split_ifs with h <;> simp [h]

end ReactionNorm

/-! ## Populations -/

section GaussianPopulation

variable {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  [Fintype D]

omit [Fintype D] in
/-- Jensen's inequality for the exponential, from its tangent line at the mean. -/
theorem exp_𝔼_le_𝔼_exp (f : ι → ℝ) : Real.exp 𝔼[f] ≤ 𝔼[fun i => Real.exp (f i)] := by
  have h : ∀ i, Real.exp 𝔼[f] + Real.exp 𝔼[f] * (f i - 𝔼[f]) ≤ Real.exp (f i) := fun i => by
    have := Real.add_one_le_exp (f i - 𝔼[f])
    calc Real.exp 𝔼[f] + Real.exp 𝔼[f] * (f i - 𝔼[f])
        = Real.exp 𝔼[f] * (f i - 𝔼[f] + 1) := by ring
      _ ≤ Real.exp 𝔼[f] * Real.exp (f i - 𝔼[f]) :=
          mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      _ = Real.exp (f i) := by rw [← Real.exp_add]; ring_nf
  calc Real.exp 𝔼[f]
      = 𝔼[fun i => Real.exp 𝔼[f] + Real.exp 𝔼[f] * (f i - 𝔼[f])] := by
        rw [𝔼_add', 𝔼_const, 𝔼_const_mul, 𝔼_sub_const, sub_self, mul_zero, add_zero]
    _ ≤ 𝔼[fun i => Real.exp (f i)] := 𝔼_mono h

/-- The mismatch of a population whose individuals deviate from their optima by `u i`: the
    squared mean deviation plus the variance of each trait (the diagonal of `P`), each weighted by
    its tolerance. -/
noncomputable def populationMismatch (ω : D → ℝ) (u : ι → D → ℝ) : ℝ :=
  ∑ d, (meanVec u d ^ 2 + phenotypicMatrix u d d) / (2 * ω d ^ 2)

/-- The mean mismatch of individuals, each in the conditions it experiences, is the population
    mismatch of their deviations from their optima. -/
theorem 𝔼_mismatch (ω : D → ℝ) (θ : A → D → ℝ) (z : ι → D → ℝ) (a : ι → A) :
    𝔼[fun i => mismatch ω θ (z i) (a i)] = populationMismatch ω (fun i => z i - θ (a i)) := by
  have h := 𝔼_weightedSqDist (fun d => 1 / (2 * ω d ^ 2)) 0 (fun i => z i - θ (a i))
  simp only [one_div, ← div_eq_inv_mul, Pi.zero_apply, sub_zero, Pi.sub_apply] at h
  simp only [mismatch, populationMismatch, add_div, Finset.sum_add_distrib]
  exact h

/-- Mean Gaussian viability is at least `exp(-population mismatch)` (Jensen's inequality). -/
theorem 𝔼_gaussianViability_ge (ω : D → ℝ) (θ : A → D → ℝ) (z : ι → D → ℝ) (a : ι → A) :
    Real.exp (-populationMismatch ω (fun i => z i - θ (a i))) ≤
      𝔼[fun i => gaussianViability ω θ (z i) (a i)] := by
  have h := exp_𝔼_le_𝔼_exp fun i => -mismatch ω θ (z i) (a i)
  rwa [𝔼_neg', 𝔼_mismatch] at h

/-- Mean Gaussian viability is below `1` unless every individual sits at its optimum: variance
    around an optimum lowers mean fitness. -/
theorem 𝔼_gaussianViability_lt_one {ω : D → ℝ} (hω : ∀ d, ω d ≠ 0) (θ : A → D → ℝ)
    (z : ι → D → ℝ) (a : ι → A) (h : ∃ i d, z i d ≠ θ (a i) d) :
    𝔼[fun i => gaussianViability ω θ (z i) (a i)] < 1 := by
  obtain ⟨i, d, hid⟩ := h
  have hm : 0 < mismatch ω θ (z i) (a i) := by
    have hpos : 0 < (z i d - θ (a i) d) ^ 2 / (2 * ω d ^ 2) := by
      have := hω d
      have : 0 < (z i d - θ (a i) d) ^ 2 := by
        have := sub_ne_zero.mpr hid
        positivity
      positivity
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun d => (z i d - θ (a i) d) ^ 2 /
      (2 * ω d ^ 2)) (fun _ _ => by positivity) (Finset.mem_univ d))
  have hlt : gaussianViability ω θ (z i) (a i) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [𝔼_eq_sum, div_lt_one (Nat.cast_pos.mpr Fintype.card_pos)]
  calc ∑ j, gaussianViability ω θ (z j) (a j)
      < ∑ _j : ι, (1 : ℝ) :=
        Finset.sum_lt_sum (fun j _ => gaussianViability_le_one ω θ (z j) (a j))
          ⟨i, Finset.mem_univ _, hlt⟩
    _ = Fintype.card ι := by simp

/-- Far from the optimum, variance in trait vectors can raise mean fitness above replacement where
    a population without variance, at the same mean trait vector, declines: two individuals
    differing in one trait `d₀` replace themselves on average, while their mean does not. -/
theorem variance_can_raise_meanFitness (d₀ : D) :
    ∃ (ω : D → ℝ) (θ : Unit → D → ℝ) (f₀ : ℝ) (z : Fin 2 → D → ℝ),
      1 ≤ 𝔼[fun i => gaussianViability ω θ (z i) () * f₀] ∧
        gaussianViability ω θ (meanVec z) () * f₀ < 1 := by
  classical
  have hm : ∀ x : ℝ, mismatch (fun _ => 1) (fun _ _ => 0) (Pi.single d₀ x) () = x ^ 2 / 2 := by
    intro x
    simp only [mismatch, sub_zero, one_pow, mul_one]
    rw [Finset.sum_eq_single d₀ (fun d _ hd => by simp [hd])
      (fun h => absurd (Finset.mem_univ d₀) h)]
    simp
  have hmean : meanVec ![Pi.single d₀ 2, Pi.single d₀ 4] = Pi.single d₀ (3 : ℝ) := by
    funext d
    simp only [meanVec, 𝔼_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fintype.card_fin, Pi.single_apply]
    split_ifs <;> norm_num
  refine ⟨fun _ => 1, fun _ _ => 0, 2 * Real.exp 2, ![Pi.single d₀ 2, Pi.single d₀ 4], ?_, ?_⟩
  · simp only [𝔼_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      gaussianViability, hm, Fintype.card_fin]
    have e1 : Real.exp (-(2 ^ 2 / 2)) * Real.exp 2 = 1 := by
      rw [← Real.exp_add]; norm_num
    have e2 : Real.exp (-(4 ^ 2 / 2)) * Real.exp 2 = Real.exp (-6) := by
      rw [← Real.exp_add]; norm_num
    have : 0 < Real.exp (-6) := Real.exp_pos _
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [e1, e2]
  · rw [hmean]
    simp only [gaussianViability, hm]
    have e : Real.exp (-(3 ^ 2 / 2)) * (2 * Real.exp 2) = 2 * Real.exp (-(5 / 2)) := by
      rw [mul_left_comm, ← Real.exp_add]; norm_num
    rw [e]
    have h52 : 2 < Real.exp (5 / 2) := by
      have := Real.add_one_lt_exp (show (5 / 2 : ℝ) ≠ 0 by norm_num)
      linarith
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp (5 / 2) := Real.exp_pos _
    rw [← div_eq_mul_inv, div_lt_one hpos]
    exact h52

/-! ### Variability of the environment -/

variable [Fintype K]

/-- Centred variation in the conditions `u` adds `M P_u Mᵀ` to the population mismatch of linear
    reaction norms with plasticity `M` and intercepts `e` uncorrelated with the conditions. -/
theorem populationMismatch_linearReactionNorm (ω : D → ℝ) (e : ι → D → ℝ) (M : Matrix D K ℝ)
    (u : ι → K → ℝ) (hu : meanVec u = 0) (h : ∀ d k, Cov[fun i => e i d, fun i => u i k] = 0) :
    populationMismatch ω (fun i => linearReactionNorm (e i) M (u i)) =
      populationMismatch ω e + ∑ d, (M * phenotypicMatrix u * Mᵀ) d d / (2 * ω d ^ 2) := by
  simp only [populationMismatch]
  rw [meanVec_linearReactionNorm, phenotypicMatrix_linearReactionNorm e M u h, hu, mulVec_zero,
    add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Matrix.add_apply]
  ring

/-- The cost of variability is never negative: its terms are variances. -/
theorem variabilityCost_nonneg (ω : D → ℝ) (M : Matrix D K ℝ) (u : ι → K → ℝ) :
    0 ≤ ∑ d, (M * phenotypicMatrix u * Mᵀ) d d / (2 * ω d ^ 2) := by
  refine Finset.sum_nonneg fun d _ => div_nonneg ?_ (by positivity)
  rw [← phenotypicMatrix_linear M 0 u, phenotypicMatrix_diag]
  exact Var_nonneg _

/-- Variability of the environment costs fitness unless plasticity tracks the optimum.
    Individuals with linear reaction norms `zᵢ = bᵢ + B aᵢ`, around an optimum `θ(a) = θ₀ + Θ a`,
    experience conditions `aᵢ = m + t σ uᵢ`: mean `m`, standard deviations `σ` multiplied by `t`,
    and draws `uᵢ`. With draws centred and uncorrelated with the intercepts, their mean mismatch is
    the mean mismatch at the mean conditions plus `t²` times a cost, which is never negative
    (`variabilityCost_nonneg`) and is zero when `B = Θ`. -/
theorem 𝔼_mismatch_scaled [DecidableEq K] (ω θ₀ : D → ℝ) (Θ B : Matrix D K ℝ) (b : ι → D → ℝ)
    (m σ : K → ℝ) (u : ι → K → ℝ) (hu : meanVec u = 0)
    (h : ∀ d k, Cov[fun i => b i d, fun i => u i k] = 0) (t : ℝ) :
    𝔼[fun i => mismatch ω (fun a => θ₀ + Θ *ᵥ a)
        (linearReactionNorm (b i) B (m + t • (diagonal σ *ᵥ u i))) (m + t • (diagonal σ *ᵥ u i))] =
      𝔼[fun i => mismatch ω (fun a => θ₀ + Θ *ᵥ a) (linearReactionNorm (b i) B m) m] +
        t ^ 2 * ∑ d, ((B - Θ) * diagonal σ * phenotypicMatrix u *
          ((B - Θ) * diagonal σ)ᵀ) d d / (2 * ω d ^ 2) := by
  rw [𝔼_mismatch, 𝔼_mismatch]
  simp only [linearReactionNorm_sub_optimum]
  have h' : ∀ d k, Cov[fun i => (b i - θ₀) d, fun i => u i k] = 0 := fun d k => by
    simp only [Pi.sub_apply]
    rw [Cov_sub_const_left]
    exact h d k
  have hcond : (fun i => linearReactionNorm (b i - θ₀) (B - Θ) (m + t • (diagonal σ *ᵥ u i))) =
      fun i => linearReactionNorm (linearReactionNorm (b i - θ₀) (B - Θ) m)
        (t • ((B - Θ) * diagonal σ)) (u i) := by
    funext i
    simp only [linearReactionNorm, mulVec_add, mulVec_smul, mulVec_mulVec, smul_mulVec]
    abel
  rw [hcond, populationMismatch_linearReactionNorm ω _ _ u hu]
  · congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Matrix.smul_mul, Matrix.smul_mul, transpose_smul, Matrix.mul_smul]
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  · intro d k
    simp only [linearReactionNorm, Pi.add_apply]
    rw [Cov_add_left', h' d k, Cov_const_left, add_zero]

end GaussianPopulation

/-! ## Selection -/

section Selection

variable {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

/-- Quantities that vary in the same direction covary non-negatively (Chebyshev's sum
    inequality). -/
theorem Cov_nonneg_of_monovary {x y : ι → ℝ} (h : Monovary x y) : 0 ≤ Cov[x, y] := by
  have hcheb := h.sum_mul_sum_le_card_mul_sum
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [Cov_eq_sub, 𝔼_eq_sum, 𝔼_eq_sum, 𝔼_eq_sum, sub_nonneg, div_mul_div_comm,
    div_le_div_iff₀ (by positivity) hN]
  nlinarith

/-- Quantities that vary in opposite directions covary non-positively. -/
theorem Cov_nonpos_of_antivary {x y : ι → ℝ} (h : Antivary x y) : Cov[x, y] ≤ 0 := by
  have hcheb := h.card_mul_sum_le_sum_mul_sum
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [Cov_eq_sub, 𝔼_eq_sum, 𝔼_eq_sum, 𝔼_eq_sum, sub_nonpos, div_mul_div_comm,
    div_le_div_iff₀ hN (by positivity)]
  nlinarith

/-- Viability selection never increases the mean mismatch: when fitness is `k exp(-mismatch)`
    with `k > 0` the same for every individual (equal fecundity and crowding), the selection
    differential of the mismatch is non-positive, whatever conditions each individual draws, so
    selection moves the trait vectors toward the optimum on average, whatever the correlations
    among traits. -/
theorem selectionDifferential_mismatch_nonpos [Fintype D] {k : ℝ} (hk : 0 < k) (ω : D → ℝ)
    (θ : A → D → ℝ) (z : ι → D → ℝ) (a : ι → A) :
    selectionDifferential (fun i => k * gaussianViability ω θ (z i) (a i))
      (fun i => mismatch ω θ (z i) (a i)) ≤ 0 := by
  have hanti : Antivary (fun i => k * gaussianViability ω θ (z i) (a i))
      (fun i => mismatch ω θ (z i) (a i)) := fun i j hij => by
    simp only [gaussianViability]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hk.le
  have hW : 0 ≤ 𝔼[fun i => k * gaussianViability ω θ (z i) (a i)] :=
    le_𝔼_of_forall_le fun i => (mul_pos hk (gaussianViability_pos ω θ (z i) (a i))).le
  exact mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hW) (Cov_nonpos_of_antivary hanti)

end Selection
