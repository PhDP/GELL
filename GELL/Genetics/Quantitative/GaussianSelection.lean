module

public import Mathlib.Algebra.Order.Chebyshev
public import GELL.Genetics.Quantitative.Development
public import GELL.Mathematics.Gaussian

@[expose] public section

/-!
# Gaussian selection on vectors of traits

Selection that falls with the mismatch between a trait vector and an optimum that depends on the
environment: `traitMismatch = (z - θ(a))ᵀ Q (z - θ(a)) / 2`. The matrix `Q` holds the strength of
selection: on each trait along the diagonal, and on combinations of traits off it (correlational
selection; Lande & Arnold 1983). Traits selected one by one, with tolerances `ω_d`, have the
diagonal matrix `Q = 1/ω²` (`traitMismatch_diagonal`). Gaussian viability is `exp(-traitMismatch)`
(Lande 1976), for any number of traits.

**Plasticity and tolerance.** A linear reaction norm `z(a) = b + B a` around an optimum
`θ(a) = θ₀ + Θ a` that moves linearly with the environment (Chevin et al. 2010) deviates from it by
the error of its intercept, `b - θ₀`, and of its plasticity, `B - Θ`. The conditions in which its
mismatch stays below a threshold widen when plasticity tracks the optimum more closely, and
perfect tracking tolerates every condition or none.

**Populations.** The mean mismatch of a population is that of its mean deviation from the optimum
plus what the variances and covariances of its deviations add, `tr(Q P) / 2`. Mean Gaussian
viability is at least `exp(-mean traitMismatch)` (Jensen's inequality), and below `1` unless every
individual sits at its optimum. Far from the optimum, variance can raise mean fitness above
replacement.

**Variability of the environment.** Variation in the conditions individuals experience adds
`(B - Θ) P_a (B - Θ)ᵀ` to the deviations. Multiplying the standard deviations of the conditions
by `t` adds `t²` times a non-negative cost to the mean mismatch, a cost that vanishes when
plasticity tracks the optimum (`B = Θ`).

**Selection.** Viability selection never increases the mean mismatch, whatever the correlations
among traits.

**Normal populations.** For traits normally distributed with means `μ` and covariance matrix `V`,
under Gaussian selection of width `W = Q⁻¹` around an optimum `θ`, mean fitness is
`√(det W / det (W + V))` times the Gaussian of width `W + V` (Lande 1976, 1979;
`integral_gaussianSelection_normal`): variance widens the fitness function seen by the mean, and
lowers its peak.

## References

* Chevin, L.-M., Lande, R. & Mace, G. M. (2010). Adaptation, plasticity, and extinction in a
  changing environment: towards a predictive theory. *PLoS Biol.* 8, e1000357.
* Lande, R. (1976). Natural selection and random genetic drift in phenotypic evolution.
  *Evolution* 30, 314–334.
* Lande, R. (1979). Quantitative genetic analysis of multivariate evolution, applied to brain:body
  size allometry. *Evolution* 33, 402–416.
* Lande, R. & Arnold, S. J. (1983). The measurement of selection on correlated characters.
  *Evolution* 37, 1210–1226.
-/

open Matrix

variable {D K A : Type*}

/-! ## Mismatch and Gaussian viability -/

section Gaussian

variable [Fintype D]

/-- Mismatch between a trait vector `z` and the optimum `θ a` in abiotic conditions `a`:
    `(z - θ(a))ᵀ Q (z - θ(a)) / 2`, where `Q` holds the strength of selection on each trait and,
    off the diagonal, on combinations of traits. -/
noncomputable def traitMismatch (Q : Matrix D D ℝ) (θ : A → D → ℝ) (z : D → ℝ) (a : A) : ℝ :=
  mismatch Q (z - θ a)

/-- **Traits selected one by one**, with tolerances `ω`: the mismatch is
    `∑_d (z_d - θ_d(a))² / 2ω_d²`. -/
theorem traitMismatch_diagonal [DecidableEq D] (ω : D → ℝ) (θ : A → D → ℝ) (z : D → ℝ) (a : A) :
    traitMismatch (diagonal fun d => (ω d ^ 2)⁻¹) θ z a =
      ∑ d, (z d - θ a d) ^ 2 / (2 * ω d ^ 2) := by
  rw [traitMismatch, mismatch_diagonal]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Pi.sub_apply, mul_comm (2 : ℝ), ← div_div, inv_mul_eq_div]

/-- A mismatch is never negative when `Q` is positive semidefinite. -/
theorem traitMismatch_nonneg {Q : Matrix D D ℝ} (hQ : Q.PosSemidef) (θ : A → D → ℝ) (z : D → ℝ)
    (a : A) : 0 ≤ traitMismatch Q θ z a :=
  mismatch_nonneg hQ _

/-- Gaussian viability around an optimum that depends on the abiotic conditions (Lande 1976), for
    any number of traits: `exp(-traitMismatch)`. -/
noncomputable def gaussianViability (Q : Matrix D D ℝ) (θ : A → D → ℝ) (z : D → ℝ) (a : A) : ℝ :=
  gaussian Q (z - θ a)

/-- Gaussian viability is the exponential of minus the mismatch. -/
theorem gaussianViability_eq (Q : Matrix D D ℝ) (θ : A → D → ℝ) (z : D → ℝ) (a : A) :
    gaussianViability Q θ z a = Real.exp (-traitMismatch Q θ z a) := rfl

/-- Gaussian viability is positive. -/
theorem gaussianViability_pos (Q : Matrix D D ℝ) (θ : A → D → ℝ) (z : D → ℝ) (a : A) :
    0 < gaussianViability Q θ z a :=
  gaussian_pos Q _

/-- Gaussian viability is at most `1`, its value at the optimum. -/
theorem gaussianViability_le_one {Q : Matrix D D ℝ} (hQ : Q.PosSemidef) (θ : A → D → ℝ)
    (z : D → ℝ) (a : A) : gaussianViability Q θ z a ≤ 1 :=
  gaussian_le_one hQ _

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
def reactionNormTolerance (Q : Matrix D D ℝ) (θ₀ : D → ℝ) (Θ : Matrix D K ℝ) (c : ℝ) (b : D → ℝ)
    (B : Matrix D K ℝ) : Set (K → ℝ) :=
  {a | traitMismatch Q (fun a => θ₀ + Θ *ᵥ a) (linearReactionNorm b B a) a ≤ c}

/-- The mismatch of a linear reaction norm is that of the reaction norm made of its errors, those
    of its intercept and of its plasticity. -/
theorem traitMismatch_reactionNorm (Q : Matrix D D ℝ) (θ₀ : D → ℝ) (Θ : Matrix D K ℝ) (b : D → ℝ)
    (B : Matrix D K ℝ) (a : K → ℝ) :
    traitMismatch Q (fun a => θ₀ + Θ *ᵥ a) (linearReactionNorm b B a) a =
      mismatch Q (linearReactionNorm (b - θ₀) (B - Θ) a) := by
  rw [traitMismatch, linearReactionNorm_sub_optimum]

/-- Plasticity that tracks the optimum more closely widens the tolerance: for a genome at the
    optimum in the reference conditions (`b = θ₀`), shrinking the error of the plasticity `B - Θ`
    by any factor `|t| ≤ 1` can only enlarge the set of tolerated conditions. -/
theorem reactionNormTolerance_subset_of_closer_plasticity {Q : Matrix D D ℝ} (hQ : Q.PosSemidef)
    (θ₀ : D → ℝ) (Θ : Matrix D K ℝ) (c : ℝ) (B : Matrix D K ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    reactionNormTolerance Q θ₀ Θ c θ₀ B ⊆ reactionNormTolerance Q θ₀ Θ c θ₀ (Θ + t • (B - Θ)) :=
  fun a ha => by
  simp only [reactionNormTolerance, Set.mem_ofPred_eq, traitMismatch_reactionNorm] at ha ⊢
  simp only [sub_self, add_sub_cancel_left, linearReactionNorm, zero_add, smul_mulVec,
    mismatch_smul] at ha ⊢
  have ht2 : t ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg t) ht
  exact (mul_le_of_le_one_left (mismatch_nonneg hQ _) ht2).trans ha

/-- With perfect plasticity, a slope that tracks the optimum's (`B = Θ`), every condition is
    tolerated or none is. -/
theorem reactionNormTolerance_perfect_plasticity (Q : Matrix D D ℝ) (θ₀ : D → ℝ) (Θ : Matrix D K ℝ)
    (c : ℝ) (b : D → ℝ) :
    reactionNormTolerance Q θ₀ Θ c b Θ = if mismatch Q (b - θ₀) ≤ c then Set.univ else ∅ := by
  ext a
  simp only [reactionNormTolerance, Set.mem_ofPred_eq, traitMismatch_reactionNorm]
  simp only [sub_self, linearReactionNorm, zero_mulVec, add_zero]
  split_ifs with h <;> simp [h]

end ReactionNorm

/-! ## Populations -/

section GaussianPopulation

variable {ι : Type*} [Fintype ι] [Fintype D]

/-- The mismatch of a population whose individuals deviate from their optima by `u i`: that of the
    mean deviation, plus what the variances and covariances of the deviations add,
    `tr(Q P) / 2`. -/
noncomputable def populationMismatch (Q : Matrix D D ℝ) (u : ι → D → ℝ) : ℝ :=
  mismatch Q (meanVec u) + trace (Q * phenotypicMatrix u) / 2

/-- The mean mismatch of deviations is the population mismatch. -/
theorem 𝔼_mismatch (Q : Matrix D D ℝ) (u : ι → D → ℝ) :
    𝔼[fun i => mismatch Q (u i)] = populationMismatch Q u := by
  simp only [mismatch, populationMismatch, div_eq_mul_inv, 𝔼_mul_const]
  rw [𝔼_dotProduct_mulVec, add_mul]

/-- The mean mismatch of individuals, each in the conditions it experiences, is the population
    mismatch of their deviations from their optima. -/
theorem 𝔼_traitMismatch (Q : Matrix D D ℝ) (θ : A → D → ℝ) (z : ι → D → ℝ) (a : ι → A) :
    𝔼[fun i => traitMismatch Q θ (z i) (a i)] = populationMismatch Q (fun i => z i - θ (a i)) :=
  𝔼_mismatch Q fun i => z i - θ (a i)

/-- Mean Gaussian viability is at least `exp(-population traitMismatch)` (Jensen's inequality). -/
theorem 𝔼_gaussianViability_ge [Nonempty ι] (Q : Matrix D D ℝ) (θ : A → D → ℝ) (z : ι → D → ℝ)
    (a : ι → A) :
    Real.exp (-populationMismatch Q (fun i => z i - θ (a i))) ≤
      𝔼[fun i => gaussianViability Q θ (z i) (a i)] := by
  have h := exp_𝔼_le_𝔼_exp fun i => -traitMismatch Q θ (z i) (a i)
  rwa [𝔼_neg', 𝔼_traitMismatch] at h

/-- Mean Gaussian viability is below `1` unless every individual sits at its optimum: variance
    around an optimum lowers mean fitness. -/
theorem 𝔼_gaussianViability_lt_one {Q : Matrix D D ℝ} (hQ : Q.PosDef) (θ : A → D → ℝ)
    (z : ι → D → ℝ) (a : ι → A) (h : ∃ i, z i ≠ θ (a i)) :
    𝔼[fun i => gaussianViability Q θ (z i) (a i)] < 1 := by
  obtain ⟨i, hi⟩ := h
  have : Nonempty ι := ⟨i⟩
  rw [𝔼_eq_sum, div_lt_one (Nat.cast_pos.mpr Fintype.card_pos)]
  calc ∑ j, gaussianViability Q θ (z j) (a j)
      < ∑ _j : ι, (1 : ℝ) :=
        Finset.sum_lt_sum (fun j _ => gaussianViability_le_one hQ.posSemidef θ (z j) (a j))
          ⟨i, Finset.mem_univ _, gaussian_lt_one hQ (sub_ne_zero.mpr hi)⟩
    _ = Fintype.card ι := by simp

/-- Far from the optimum, variance in trait vectors can raise mean fitness above replacement where
    a population without variance, at the same mean trait vector, declines: two individuals
    differing in one trait `d₀` replace themselves on average, while their mean does not. -/
theorem variance_can_raise_meanFitness (d₀ : D) :
    ∃ (Q : Matrix D D ℝ) (θ : Unit → D → ℝ) (f₀ : ℝ) (z : Fin 2 → D → ℝ),
      Q.PosDef ∧ 1 ≤ 𝔼[fun i => gaussianViability Q θ (z i) () * f₀] ∧
        gaussianViability Q θ (meanVec z) () * f₀ < 1 := by
  classical
  have hm : ∀ x : ℝ, gaussianViability (1 : Matrix D D ℝ) (fun _ _ => 0) (Pi.single d₀ x) () =
      Real.exp (-(x ^ 2 / 2)) := by
    intro x
    rw [gaussianViability, gaussian, show (fun _ => 0 : D → ℝ) = 0 from rfl, sub_zero, mismatch,
      one_mulVec, single_dotProduct, Pi.single_eq_same, ← sq]
  have hmean : meanVec ![Pi.single d₀ 2, Pi.single d₀ 4] = Pi.single d₀ (3 : ℝ) := by
    funext d
    simp only [meanVec, 𝔼_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fintype.card_fin, Pi.single_apply]
    split_ifs <;> norm_num
  refine ⟨1, fun _ _ => 0, 2 * Real.exp 2, ![Pi.single d₀ 2, Pi.single d₀ 4], PosDef.one, ?_, ?_⟩
  · simp only [𝔼_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hm,
      Fintype.card_fin]
    have e1 : Real.exp (-(2 ^ 2 / 2)) * Real.exp 2 = 1 := by
      rw [← Real.exp_add]; norm_num
    have : 0 < Real.exp (-(4 ^ 2 / 2)) * Real.exp 2 := by positivity
    rw [le_div_iff₀ (by norm_num)]
    push_cast
    linarith
  · rw [hmean, hm]
    have e : Real.exp (-(3 ^ 2 / 2)) * (2 * Real.exp 2) = 2 * Real.exp (-(5 / 2)) := by
      rw [mul_left_comm, ← Real.exp_add]; norm_num
    rw [e, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    have := Real.add_one_lt_exp (show (5 / 2 : ℝ) ≠ 0 by norm_num)
    linarith

/-! ### Variability of the environment -/

variable [Fintype K]

/-- What variation in the conditions `u` costs to reaction norms that deviate from the optimum by
    `M u`: `tr(Q M P_u Mᵀ) / 2`. -/
noncomputable def variabilityCost (Q : Matrix D D ℝ) (M : Matrix D K ℝ) (u : ι → K → ℝ) : ℝ :=
  trace (Q * (M * phenotypicMatrix u * Mᵀ)) / 2

/-- The cost of variability is the mean mismatch of the deviations from their mean. -/
theorem variabilityCost_eq_𝔼 [Nonempty ι] (Q : Matrix D D ℝ) (M : Matrix D K ℝ)
    (u : ι → K → ℝ) :
    variabilityCost Q M u = 𝔼[fun i => mismatch Q (M *ᵥ u i + -(M *ᵥ meanVec u))] := by
  rw [𝔼_mismatch, populationMismatch, phenotypicMatrix_linear, meanVec_add, meanVec_mulVec,
    meanVec_const, add_neg_cancel, mismatch_zero, zero_add, variabilityCost]

/-- The cost of variability is never negative. -/
theorem variabilityCost_nonneg {Q : Matrix D D ℝ} (hQ : Q.PosSemidef) (M : Matrix D K ℝ)
    (u : ι → K → ℝ) : 0 ≤ variabilityCost Q M u := by
  rcases isEmpty_or_nonempty ι with h | h
  · have h0 : phenotypicMatrix u = 0 := by
      ext d e
      simp [covMatrix, Cov, 𝔼]
    simp [variabilityCost, h0]
  · rw [variabilityCost_eq_𝔼]
    exact 𝔼_nonneg fun i => mismatch_nonneg hQ _

/-- Plasticity that tracks the optimum leaves no cost to variability. -/
@[simp] theorem variabilityCost_zero (Q : Matrix D D ℝ) (u : ι → K → ℝ) :
    variabilityCost Q (0 : Matrix D K ℝ) u = 0 := by
  simp [variabilityCost]

/-- Centred variation in the conditions `u` adds its `variabilityCost` to the population mismatch
    of linear reaction norms with plasticity `M` and intercepts `e` uncorrelated with the
    conditions. -/
theorem populationMismatch_linearReactionNorm (Q : Matrix D D ℝ) (e : ι → D → ℝ) (M : Matrix D K ℝ)
    (u : ι → K → ℝ) (hu : meanVec u = 0) (h : ∀ d k, Cov[fun i => e i d, fun i => u i k] = 0) :
    populationMismatch Q (fun i => linearReactionNorm (e i) M (u i)) =
      populationMismatch Q e + variabilityCost Q M u := by
  simp only [populationMismatch, variabilityCost]
  rw [meanVec_linearReactionNorm, phenotypicMatrix_linearReactionNorm e M u h, hu, mulVec_zero,
    add_zero, mul_add, trace_add]
  ring

/-- Variability of the environment costs fitness unless plasticity tracks the optimum.
    Individuals with linear reaction norms `zᵢ = bᵢ + B aᵢ`, around an optimum `θ(a) = θ₀ + Θ a`,
    experience conditions `aᵢ = m + t σ uᵢ`: mean `m`, standard deviations `σ` multiplied by `t`,
    and draws `uᵢ`. With draws centred and uncorrelated with the intercepts, their mean mismatch is
    the mean mismatch at the mean conditions plus `t²` times a cost, which is never negative
    (`variabilityCost_nonneg`) and is zero when `B = Θ`. -/
theorem 𝔼_traitMismatch_scaled [DecidableEq K] (Q : Matrix D D ℝ) (θ₀ : D → ℝ) (Θ B : Matrix D K ℝ)
    (b : ι → D → ℝ) (m σ : K → ℝ) (u : ι → K → ℝ) (hu : meanVec u = 0)
    (h : ∀ d k, Cov[fun i => b i d, fun i => u i k] = 0) (t : ℝ) :
    𝔼[fun i => traitMismatch Q (fun a => θ₀ + Θ *ᵥ a)
        (linearReactionNorm (b i) B (m + t • (diagonal σ *ᵥ u i))) (m + t • (diagonal σ *ᵥ u i))] =
      𝔼[fun i => traitMismatch Q (fun a => θ₀ + Θ *ᵥ a) (linearReactionNorm (b i) B m) m] +
        t ^ 2 * variabilityCost Q ((B - Θ) * diagonal σ) u := by
  simp only [traitMismatch_reactionNorm]
  rw [𝔼_mismatch, 𝔼_mismatch]
  have hcond : (fun i => linearReactionNorm (b i - θ₀) (B - Θ) (m + t • (diagonal σ *ᵥ u i))) =
      fun i => linearReactionNorm (linearReactionNorm (b i - θ₀) (B - Θ) m)
        (t • ((B - Θ) * diagonal σ)) (u i) := by
    funext i
    simp only [linearReactionNorm, mulVec_add, mulVec_smul, mulVec_mulVec, smul_mulVec]
    abel
  rw [hcond, populationMismatch_linearReactionNorm Q _ _ u hu]
  · congr 1
    simp only [variabilityCost, Matrix.smul_mul, transpose_smul, Matrix.mul_smul, trace_smul,
      smul_eq_mul]
    ring
  · intro d k
    simp only [linearReactionNorm, Pi.add_apply, sub_eq_add_neg]
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp [Cov, 𝔼]
    · rw [Cov_add_left', Cov_add_left', h d k, Cov_const_left, Cov_const_left, add_zero, add_zero]

end GaussianPopulation

/-! ## Selection -/

section Selection

variable {ι : Type*} [Fintype ι]

/-- Viability selection never increases the mean mismatch: when fitness is `k exp(-traitMismatch)`
    with `k > 0` the same for every individual (equal fecundity and crowding), the selection
    differential of the mismatch is non-positive, whatever conditions each individual draws, so
    selection moves the trait vectors toward the optimum on average, whatever the correlations
    among traits. -/
theorem selectionDifferential_traitMismatch_nonpos [Fintype D] {k : ℝ} (hk : 0 < k)
    (Q : Matrix D D ℝ) (θ : A → D → ℝ) (z : ι → D → ℝ) (a : ι → A) :
    selectionDifferential (fun i => k * gaussianViability Q θ (z i) (a i))
      (fun i => traitMismatch Q θ (z i) (a i)) ≤ 0 := by
  have hanti : Antivary (fun i => k * gaussianViability Q θ (z i) (a i))
      (fun i => traitMismatch Q θ (z i) (a i)) := fun i j hij => by
    simp only [gaussianViability_eq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hk.le
  have hW : 0 ≤ 𝔼[fun i => k * gaussianViability Q θ (z i) (a i)] :=
    𝔼_nonneg fun i => (mul_pos hk (gaussianViability_pos Q θ (z i) (a i))).le
  exact mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hW) (Cov_nonpos_of_antivary hanti)

end Selection

/-! ## Normally distributed traits -/

section Normal

open Real MeasureTheory

variable [Fintype D] [DecidableEq D]

/-- **Mean fitness under Gaussian selection** (Lande 1976, 1979). For traits normally distributed
    with means `μ` and covariance matrix `V`, under Gaussian selection of width `W` around an
    optimum, mean fitness is `√(det W / det (W + V))` times the viability of the mean trait vector
    under selection of width `W + V`. The mean sees a wider fitness function, with a lower peak. -/
theorem integral_gaussianSelection_normal {W V : Matrix D D ℝ} (hW : W.PosDef) (hV : V.PosDef)
    (θ : A → D → ℝ) (a : A) (μ : D → ℝ) :
    ∫ y : D → ℝ, gaussianViability W⁻¹ θ y a * normalDensity V (y - μ) =
      √(W.det / (W + V).det) * gaussianViability (W + V)⁻¹ θ μ a := by
  have h := integral_gaussian_normal hW hV (θ a - μ)
  rw [← integral_sub_right_eq_self
    (fun y => gaussian W⁻¹ (θ a - μ - y) * normalDensity V y) μ] at h
  rw [gaussianViability, ← neg_sub (θ a) μ, gaussian_neg, ← h]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change gaussian W⁻¹ (y - θ a) * normalDensity V (y - μ) =
    gaussian W⁻¹ (θ a - μ - (y - μ)) * normalDensity V (y - μ)
  rw [sub_sub_sub_cancel_right, ← neg_sub y (θ a), gaussian_neg]

end Normal
