module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Statistics for a finite population

Expectation, covariance, and variance over a finite population with uniform weights (`1/N`),
wrapping Mathlib's measure-theoretic definitions so derivations stay in statistical notation.
-/

open MeasureTheory

-- We cannot `open ProbabilityTheory`: its scoped `𝔼[X]` notation (for the volume measure)
-- would collide with ours, so the names we need are opened one by one.
open ProbabilityTheory (covariance variance covariance_comm covariance_add_left
  covariance_add_right covariance_sub_right covariance_const_right covariance_const_mul_right
  covariance_self covariance_eq_sub variance_nonneg variance_add)

/-- The uniform measure over a finite population where every individual weighs `1/N`
    (the zero measure when the population is empty). -/
noncomputable def pop (ι : Type*) [Fintype ι] [MeasurableSpace ι] : Measure ι :=
  Measure.uniformOfFinset Finset.univ

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι]

/-- The population's total mass: `1` if it has members, `0` if it is empty. -/
lemma pop_univ : pop ι Set.univ = (Fintype.card ι : ENNReal) * (Fintype.card ι : ENNReal)⁻¹ := by
  simp [pop, Measure.uniformOfFinset]

instance [Nonempty ι] : IsProbabilityMeasure (pop ι) :=
  ⟨by rw [pop_univ]; exact ENNReal.mul_inv_cancel (by simp) (by simp)⟩

instance : IsFiniteMeasure (pop ι) := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨by simp [pop_univ]⟩
  · infer_instance

/-- Expectation over the population. -/
noncomputable def 𝔼 (f : ι → ℝ) : ℝ := ∫ i, f i ∂(pop ι)

@[inherit_doc] notation "𝔼[" f "]" => 𝔼 f

/-- Covariance of two traits over the population. -/
noncomputable def Cov (f g : ι → ℝ) : ℝ := covariance f g (pop ι)

@[inherit_doc] notation "Cov[" f ", " g "]" => Cov f g

/-- Variance: the covariance of a trait with itself. -/
noncomputable def Var (f : ι → ℝ) : ℝ := variance f (pop ι)

@[inherit_doc] notation "Var[" f "]" => Var f

/-- The least-squares regression slope of `y` on `x`. Returns `0` when `Var[x] = 0` (Lean's
    `c / 0 = 0`): a predictor that does not vary predicts nothing. -/
noncomputable def regressionSlope (x y : ι → ℝ) : ℝ := Cov x y / Var[x]

/-! ## Facts that hold on any finite population -/

/-- Useful lemma that the expectation of the all-zero function is 0. -/
@[simp] lemma 𝔼_const_zero : 𝔼[fun _ : ι => (0 : ℝ)] = 0 := by simp [𝔼]

/-- Expectation of a negative. -/
lemma 𝔼_neg (f : ι → ℝ) : 𝔼[-f] = -𝔼[f] := integral_neg f

/-- Pointwise expectation of a negative. -/
lemma 𝔼_neg' (f : ι → ℝ) : 𝔼[fun i => -f i] = -𝔼[f] := integral_neg f

/-- Expectation commutes with scaling by a constant: `E[fun i => c * f i] = c * E[f]`. -/
lemma 𝔼_const_mul (c : ℝ) (f : ι → ℝ) : 𝔼[fun i => c * f i] = c * 𝔼[f] := integral_const_mul c f

/-- Expectation commutes with right-multiplication by a constant. -/
lemma 𝔼_mul_const (f : ι → ℝ) (c : ℝ) : 𝔼[fun i => f i * c] = 𝔼[f] * c := integral_mul_const c f

/-- Covariance is symmetric: `Cov[f, g] = Cov[g, f]`. -/
lemma Cov_comm (f g : ι → ℝ) : Cov f g = Cov g f := covariance_comm f g

/-- Covariance is linear in its second argument when scaled by a constant:
    `Cov[f, fun i => c * g i] = c * Cov[f, g]`. -/
lemma Cov_const_mul_right (f : ι → ℝ) (c : ℝ) (g : ι → ℝ) :
    Cov f (fun i => c * g i) = c * Cov f g := covariance_const_mul_right c

/-- Covariance is linear in its first argument when scaled by a constant. -/
lemma Cov_const_mul_left (c : ℝ) (f g : ι → ℝ) :
    Cov (fun i => c * f i) g = c * Cov f g := by
  rw [Cov_comm, Cov_const_mul_right, Cov_comm]

/-- Variance is never negative: `Var[f] = E[(f - E[f])²]`, an average of squares. -/
theorem Var_nonneg (f : ι → ℝ) : 0 ≤ Var[f] := variance_nonneg f (pop ι)

variable [DiscreteMeasurableSpace ι]

/-- Every trait on a finite population is square-integrable, so the `MemLp` side condition
    Mathlib's covariance lemmas ask for is always free here. -/
lemma memLp_pop (f : ι → ℝ) : MemLp f 2 (pop ι) := MemLp.of_discrete

lemma integrable_pop (f : ι → ℝ) : Integrable f (pop ι) := (memLp_pop f).integrable (by norm_num)

/-- Pointwise monotonicity of expectation. -/
lemma 𝔼_mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : 𝔼[f] ≤ 𝔼[g] :=
  integral_mono (integrable_pop f) (integrable_pop g) h

/-- Expectation is additive: `E[f + g] = E[f] + E[g]`. -/
lemma 𝔼_add (f g : ι → ℝ) : 𝔼[f + g] = 𝔼[f] + 𝔼[g] :=
  integral_add (integrable_pop f) (integrable_pop g)

/-- Pointwise expectation of a sum. -/
lemma 𝔼_add' (f g : ι → ℝ) : 𝔼[fun i => f i + g i] = 𝔼[f] + 𝔼[g] :=
  𝔼_add f g

/-- Expectation is subtractive: `E[f - g] = E[f] - E[g]`. -/
lemma 𝔼_sub (f g : ι → ℝ) : 𝔼[f - g] = 𝔼[f] - 𝔼[g] :=
  integral_sub (integrable_pop f) (integrable_pop g)

/-- Pointwise expectation of a difference. -/
lemma 𝔼_sub' (f g : ι → ℝ) : 𝔼[fun i => f i - g i] = 𝔼[f] - 𝔼[g] :=
  𝔼_sub f g

/-- Mathlib's `Var` is defined via `evariance` in `ℝ≥0∞`, so rewriting `Cov[f, f]` to `Var[f]`
    requires an explicit lemma. -/
lemma Cov_self (f : ι → ℝ) : Cov f f = Var[f] :=
  covariance_self Measurable.of_discrete.aemeasurable

/-- Covariance is additive in its first argument: `Cov[f + h, g] = Cov[f, g] + Cov[h, g]`. -/
lemma Cov_add_left (f h g : ι → ℝ) : Cov (f + h) g = Cov f g + Cov h g :=
  covariance_add_left (memLp_pop f) (memLp_pop h) (memLp_pop g)

/-- Pointwise additivity of covariance in its first argument. -/
lemma Cov_add_left' (f h g : ι → ℝ) : Cov (fun i => f i + h i) g = Cov f g + Cov h g :=
  Cov_add_left f h g

/-- Covariance is additive in its second argument: `Cov[f, g + h] = Cov[f, g] + Cov[f, h]`. -/
lemma Cov_add_right (f g h : ι → ℝ) : Cov f (g + h) = Cov f g + Cov f h :=
  covariance_add_right (memLp_pop f) (memLp_pop g) (memLp_pop h)

/-- Pointwise additivity of covariance in its second argument. -/
lemma Cov_add_right' (f g h : ι → ℝ) : Cov f (fun i => g i + h i) = Cov f g + Cov f h :=
  Cov_add_right f g h

/-- Covariance is subtractive in its second argument: `Cov[f, g - h] = Cov[f, g] - Cov[f, h]`. -/
lemma Cov_sub_right (f g h : ι → ℝ) : Cov f (g - h) = Cov f g - Cov f h :=
  covariance_sub_right (memLp_pop f) (memLp_pop g) (memLp_pop h)

/-- Pointwise subtractivity of covariance in its second argument. -/
lemma Cov_sub_right' (f g h : ι → ℝ) : Cov f (fun i => g i - h i) = Cov f g - Cov f h :=
  Cov_sub_right f g h

/-- Covariance is subtractive in its first argument. -/
lemma Cov_sub_left (f h g : ι → ℝ) : Cov (f - h) g = Cov f g - Cov h g := by
  rw [Cov_comm, Cov_sub_right, Cov_comm g f, Cov_comm g h]

/-- Pointwise subtractivity of covariance in its first argument. -/
lemma Cov_sub_left' (f h g : ι → ℝ) : Cov (fun i => f i - h i) g = Cov f g - Cov h g :=
  Cov_sub_left f h g

/-- Variance of a sum: `Var[f + g] = Var[f] + Var[g] + 2·Cov[f, g]`. -/
lemma Var_add (f g : ι → ℝ) : Var[f + g] = Var[f] + Var[g] + 2 * Cov f g := by
  rw [Var, variance_add (memLp_pop f) (memLp_pop g)]
  show Var[f] + 2 * Cov f g + Var[g] = _
  ring

/-- Pointwise variance of a sum. -/
lemma Var_add' (f g : ι → ℝ) : Var[fun i => f i + g i] = Var[f] + Var[g] + 2 * Cov f g :=
  Var_add f g

/-- Scaling every member by `c` scales the variance by `c²`. -/
lemma Var_const_mul (c : ℝ) (f : ι → ℝ) : Var[fun i => c * f i] = c ^ 2 * Var[f] := by
  rw [← Cov_self, Cov_const_mul_right, Cov_comm, Cov_const_mul_right, Cov_self]
  ring

/-- Variance of a difference: `Var[f - g] = Var[f] + Var[g] - 2·Cov[f, g]`. -/
lemma Var_sub (f g : ι → ℝ) : Var[f - g] = Var[f] + Var[g] - 2 * Cov f g := by
  have h : f - g = f + fun i => (-1 : ℝ) * g i := by funext i; simp [sub_eq_add_neg]
  rw [h, Var_add, Var_const_mul, Cov_const_mul_right]
  ring

/-- Pointwise variance of a difference. -/
lemma Var_sub' (f g : ι → ℝ) : Var[fun i => f i - g i] = Var[f] + Var[g] - 2 * Cov f g :=
  Var_sub f g

/-- Expectation of a finite sum of traits. -/
lemma 𝔼_finsetSum {κ : Type*} (s : Finset κ) (f : κ → ι → ℝ) :
    𝔼[fun i => ∑ k ∈ s, f k i] = ∑ k ∈ s, 𝔼[f k] :=
  integral_finsetSum s fun k _ => integrable_pop (f k)

/-- Covariance with a finite sum of traits in the second argument. -/
lemma Cov_finsetSum_right {κ : Type*} (f : ι → ℝ) (s : Finset κ) (g : κ → ι → ℝ) :
    Cov f (fun i => ∑ k ∈ s, g k i) = ∑ k ∈ s, Cov f (g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Cov, covariance]
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    rw [Cov_add_right', ih]

/-! ## Facts that need the population to be nonempty -/

variable [Nonempty ι]

omit [DiscreteMeasurableSpace ι] in
/-- Expectation of a constant function is that constant. -/
lemma 𝔼_const (c : ℝ) : 𝔼[fun _ : ι => c] = c := by simp [𝔼]

omit [DiscreteMeasurableSpace ι] in
/-- Covariance with a constant on the right is zero. -/
lemma Cov_const_right (f : ι → ℝ) (c : ℝ) : Cov f (fun _ : ι => c) = 0 :=
  covariance_const_right c

omit [DiscreteMeasurableSpace ι] in
/-- Covariance with a constant on the left is zero. -/
lemma Cov_const_left (c : ℝ) (f : ι → ℝ) : Cov (fun _ : ι => c) f = 0 := by
  rw [Cov_comm, Cov_const_right]

/-- `Cov` in the `E[fg] - E[f]E[g]` form the derivations use. -/
lemma Cov_eq_sub (f g : ι → ℝ) : Cov f g = 𝔼[fun i => f i * g i] - 𝔼[f] * 𝔼[g] :=
  covariance_eq_sub (memLp_pop f) (memLp_pop g)

/-- Covariance as expected product with deviation from the mean. -/
lemma Cov_eq_𝔼_mul_sub (f g : ι → ℝ) : Cov f g = 𝔼[fun i => g i * (f i - 𝔼[f])] := by
  have h : (fun i => g i * (f i - 𝔼[f])) = fun i => f i * g i - 𝔼[f] * g i := by
    funext i; ring
  rw [h, 𝔼_sub', 𝔼_const_mul, Cov_eq_sub]

/-- Shifting every member by `c` shifts the mean by `c`. -/
lemma 𝔼_add_const (f : ι → ℝ) (c : ℝ) : 𝔼[fun i => f i + c] = 𝔼[f] + c := by
  rw [𝔼_add', 𝔼_const]

/-- Subtracting a constant shifts the mean by `-c`. -/
lemma 𝔼_sub_const (f : ι → ℝ) (c : ℝ) : 𝔼[fun i => f i - c] = 𝔼[f] - c := by
  rw [𝔼_sub', 𝔼_const]

/-- Expectation of an affine transformation `a + b * f`. -/
lemma 𝔼_affine (a b : ℝ) (f : ι → ℝ) : 𝔼[fun i => a + b * f i] = a + b * 𝔼[f] := by
  rw [𝔼_add', 𝔼_const, 𝔼_const_mul]

/-- Subtracting a constant in the second argument leaves covariance unchanged. -/
lemma Cov_sub_const_right (f g : ι → ℝ) (c : ℝ) : Cov f (fun i => g i - c) = Cov f g := by
  rw [Cov_sub_right', Cov_const_right, sub_zero]

/-- Subtracting a constant in the first argument leaves covariance unchanged. -/
lemma Cov_sub_const_left (f : ι → ℝ) (c : ℝ) (g : ι → ℝ) :
    Cov (fun i => f i - c) g = Cov f g := by
  rw [Cov_sub_left', Cov_const_left, sub_zero]

/-- Covariance with an affine transformation `a + b * g` in the second argument. -/
lemma Cov_affine_right (f : ι → ℝ) (a b : ℝ) (g : ι → ℝ) :
    Cov f (fun i => a + b * g i) = b * Cov f g := by
  rw [Cov_add_right', Cov_const_right, zero_add, Cov_const_mul_right]

/-- Covariance with an affine transformation `a + b * f` in the first argument. -/
lemma Cov_affine_left (a b : ℝ) (f g : ι → ℝ) :
    Cov (fun i => a + b * f i) g = b * Cov f g := by
  rw [Cov_comm, Cov_affine_right, Cov_comm]

/-- Shifting every member by `c` leaves the variance alone. -/
lemma Var_add_const (f : ι → ℝ) (c : ℝ) : Var[fun i => f i + c] = Var[f] := by
  rw [Var_add', ← Cov_self (fun _ => c), Cov_const_right, Cov_const_right]
  ring

/-- Subtracting a constant leaves the variance alone. -/
lemma Var_sub_const (f : ι → ℝ) (c : ℝ) : Var[fun i => f i - c] = Var[f] := by
  have h : (fun i => f i - c) = fun i => f i + -c := by funext i; ring
  rw [h, Var_add_const]

/-- Variance of an affine transformation `a + b * f` is `b² * Var[f]`. -/
lemma Var_affine (a b : ℝ) (f : ι → ℝ) : Var[fun i => a + b * f i] = b ^ 2 * Var[f] := by
  have h : (fun i => a + b * f i) = fun i => b * f i + a := by funext i; ring
  rw [h, Var_add_const, Var_const_mul]

/-- The expectation is the plain average. -/
lemma 𝔼_eq_sum (f : ι → ℝ) : 𝔼[f] = (∑ i, f i) / Fintype.card ι := by
  rw [𝔼, pop, Measure.uniformOfFinset,
    integral_finsetSum_measure fun _ _ => Integrable.of_finite.smul_measure (by simp)]
  simp [div_eq_inv_mul, Finset.mul_sum]

/-- Same as `𝔼_eq_sum` without assuming the population is nonempty. -/
lemma 𝔼_eq_sum' {κ : Type*} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    (f : κ → ℝ) : 𝔼[f] = (∑ i, f i) / Fintype.card κ := by
  rcases isEmpty_or_nonempty κ with h | h
  · simp [𝔼, integral_of_isEmpty]
  · exact 𝔼_eq_sum f

/-! ## Deviations from a target -/

/-- Mean cross-product of deviations from constants `a` and `b`. -/
lemma 𝔼_mul_sub_const (f g : ι → ℝ) (a b : ℝ) :
    𝔼[fun i => (f i - a) * (g i - b)] = Cov f g + (𝔼[f] - a) * (𝔼[g] - b) := by
  have h : (fun i => (f i - a) * (g i - b))
      = fun i => (f i * g i - a * g i) + (-b * f i + a * b) := by
    funext i; ring
  rw [h, 𝔼_add', 𝔼_sub', 𝔼_add', 𝔼_const_mul, 𝔼_const_mul, 𝔼_const, Cov_eq_sub]
  ring

/-- Mean squared deviation from a constant `c`: `E[(f - c)²] = Var[f] + (E[f] - c)²`. -/
lemma 𝔼_sq_sub_const (f : ι → ℝ) (c : ℝ) :
    𝔼[fun i => (f i - c) ^ 2] = Var[f] + (𝔼[f] - c) ^ 2 := by
  have h := 𝔼_mul_sub_const f f c c
  simp only [← sq, Cov_self] at h
  exact h

/-- The variance is the mean squared deviation from the mean. -/
lemma Var_eq_𝔼_sq (f : ι → ℝ) : Var[f] = 𝔼[fun i => (f i - 𝔼[f]) ^ 2] := by
  rw [𝔼_sq_sub_const, sub_self, sq, mul_zero, add_zero]

/-- The variance from the first two raw moments: `Var[z] = E[z²] - E[z]²`. -/
lemma Var_eq_𝔼_sq_sub (z : ι → ℝ) : Var[z] = 𝔼[fun i => z i ^ 2] - 𝔼[z] ^ 2 := by
  rw [← Cov_self, Cov_eq_sub]
  simp only [sq]

/-! ## The population and its members -/

/-- Somebody sits at or below the average. -/
lemma exists_le_𝔼 (f : ι → ℝ) : ∃ i, f i ≤ 𝔼[f] := by
  have h : ∑ i, f i ≤ ∑ _i : ι, 𝔼[f] := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, 𝔼_eq_sum,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h
  exact ⟨i, hi⟩

/-- Somebody sits at or above the average. -/
lemma exists_𝔼_le (f : ι → ℝ) : ∃ i, 𝔼[f] ≤ f i := by
  obtain ⟨i, hi⟩ := exists_le_𝔼 (-f)
  exact ⟨i, neg_le_neg_iff.mp (hi.trans_eq (𝔼_neg f))⟩

/-- If every member is at least `c`, so is the average. -/
lemma le_𝔼_of_forall_le {f : ι → ℝ} {c : ℝ} (h : ∀ i, c ≤ f i) : c ≤ 𝔼[f] := by
  obtain ⟨i, hi⟩ := exists_le_𝔼 f
  exact (h i).trans hi

/-- If every member is at most `c`, so is the average. -/
lemma 𝔼_le_of_forall_le {f : ι → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) : 𝔼[f] ≤ c := by
  obtain ⟨i, hi⟩ := exists_𝔼_le f
  exact hi.trans (h i)

/-- If every member is non-negative and at least one is strictly positive, the average is
    strictly positive. -/
lemma 𝔼_pos_of_nonneg {f : ι → ℝ} (h0 : ∀ i, 0 ≤ f i) (hpos : ∃ i, 0 < f i) : 0 < 𝔼[f] := by
  obtain ⟨i₀, hi₀⟩ := hpos
  rw [𝔼_eq_sum]
  exact div_pos (Finset.sum_pos' (fun i _ => h0 i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩)
    (Nat.cast_pos.mpr Fintype.card_pos)

/-- A trait with no variance takes the same value, its mean, in every member. -/
lemma eq_𝔼_of_Var_eq_zero {f : ι → ℝ} (h : Var[f] = 0) (i : ι) : f i = 𝔼[f] := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [Var_eq_𝔼_sq, 𝔼_eq_sum, div_eq_zero_iff, or_iff_left hN.ne'] at h
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (f j - 𝔼[f]))).1 h i
    (Finset.mem_univ i)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- A trait with no variance covaries with nothing. -/
lemma Cov_eq_zero_of_Var_eq_zero (g : ι → ℝ) {f : ι → ℝ} (h : Var[f] = 0) : Cov g f = 0 := by
  have hf : f = fun _ => 𝔼[f] := funext (eq_𝔼_of_Var_eq_zero h)
  rw [hf, Cov_const_right]
