module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Statistics for a finite population

Expectation, covariance, and variance over a finite population in which every individual weighs
the same. They are plain averages, `0` when the population is empty, so that most laws hold for
any finite population. Under the uniform measure on the population, they are Mathlib's integral,
covariance and variance (`𝔼_eq_integral`, `Cov_eq_covariance`, `Var_eq_variance`).

Two ways to split a variable leave uncorrelated parts, so that the variances of the parts add up:
the means of classes, such as families or the records of an individual (`classMean`,
`Var_eq_Var_classMean_add`), and the least-squares regression on predictors, in
`GELL.Mathematics.Regression`. When individuals do not weigh the same, see `FreqDist` in
`GELL.Mathematics.Frequencies`.
-/

variable {ι : Type*} [Fintype ι]

/-- Expectation over the population: the plain average, `0` when the population is empty. -/
noncomputable def 𝔼 (f : ι → ℝ) : ℝ := (∑ i, f i) / Fintype.card ι

@[inherit_doc] notation "𝔼[" f "]" => 𝔼 f

/-- Covariance of two traits over the population: the mean product of their deviations. -/
noncomputable def Cov (f g : ι → ℝ) : ℝ := 𝔼[fun i => (f i - 𝔼[f]) * (g i - 𝔼[g])]

@[inherit_doc] notation "Cov[" f ", " g "]" => Cov f g

/-- Variance: the mean squared deviation from the mean. -/
noncomputable def Var (f : ι → ℝ) : ℝ := 𝔼[fun i => (f i - 𝔼[f]) ^ 2]

@[inherit_doc] notation "Var[" f "]" => Var f

/-! ## Expectation -/

/-- The expectation is the plain average. -/
lemma 𝔼_eq_sum (f : ι → ℝ) : 𝔼[f] = (∑ i, f i) / Fintype.card ι := rfl

/-- The expectation of the all-zero function is `0`. -/
@[simp] lemma 𝔼_const_zero : 𝔼[fun _ : ι => (0 : ℝ)] = 0 := by simp [𝔼]

/-- Expectation is additive: `E[f + g] = E[f] + E[g]`. -/
lemma 𝔼_add (f g : ι → ℝ) : 𝔼[f + g] = 𝔼[f] + 𝔼[g] := by
  simp only [𝔼, Pi.add_apply, Finset.sum_add_distrib, add_div]

/-- Pointwise expectation of a sum. -/
lemma 𝔼_add' (f g : ι → ℝ) : 𝔼[fun i => f i + g i] = 𝔼[f] + 𝔼[g] :=
  𝔼_add f g

/-- Expectation commutes with scaling by a constant: `E[fun i => c * f i] = c * E[f]`. -/
lemma 𝔼_const_mul (c : ℝ) (f : ι → ℝ) : 𝔼[fun i => c * f i] = c * 𝔼[f] := by
  simp only [𝔼, ← Finset.mul_sum, mul_div_assoc]

/-- Expectation commutes with right-multiplication by a constant. -/
lemma 𝔼_mul_const (f : ι → ℝ) (c : ℝ) : 𝔼[fun i => f i * c] = 𝔼[f] * c := by
  simp only [mul_comm _ c, 𝔼_const_mul]

/-- Expectation of a negative. -/
lemma 𝔼_neg (f : ι → ℝ) : 𝔼[-f] = -𝔼[f] := by
  simp only [𝔼, Pi.neg_apply, Finset.sum_neg_distrib, neg_div]

/-- Pointwise expectation of a negative. -/
lemma 𝔼_neg' (f : ι → ℝ) : 𝔼[fun i => -f i] = -𝔼[f] := 𝔼_neg f

/-- Expectation is subtractive: `E[f - g] = E[f] - E[g]`. -/
lemma 𝔼_sub (f g : ι → ℝ) : 𝔼[f - g] = 𝔼[f] - 𝔼[g] := by
  simp only [𝔼, Pi.sub_apply, Finset.sum_sub_distrib, sub_div]

/-- Pointwise expectation of a difference. -/
lemma 𝔼_sub' (f g : ι → ℝ) : 𝔼[fun i => f i - g i] = 𝔼[f] - 𝔼[g] :=
  𝔼_sub f g

/-- Expectation of a finite sum of traits. -/
lemma 𝔼_finsetSum {κ : Type*} (s : Finset κ) (f : κ → ι → ℝ) :
    𝔼[fun i => ∑ k ∈ s, f k i] = ∑ k ∈ s, 𝔼[f k] := by
  simp only [𝔼, ← Finset.sum_div]
  rw [Finset.sum_comm]

/-- Pointwise monotonicity of expectation. -/
lemma 𝔼_mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : 𝔼[f] ≤ 𝔼[g] :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

/-- The average of nonnegative values is nonnegative. -/
lemma 𝔼_nonneg {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ 𝔼[f] :=
  𝔼_const_zero.symm.trans_le (𝔼_mono h)

/-- Expectation of a constant function is that constant. -/
lemma 𝔼_const [Nonempty ι] (c : ℝ) : 𝔼[fun _ : ι => c] = c := by
  rw [𝔼, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Shifting every member by `c` shifts the mean by `c`. -/
lemma 𝔼_add_const [Nonempty ι] (f : ι → ℝ) (c : ℝ) : 𝔼[fun i => f i + c] = 𝔼[f] + c := by
  rw [𝔼_add', 𝔼_const]

/-- Subtracting a constant shifts the mean by `-c`. -/
lemma 𝔼_sub_const [Nonempty ι] (f : ι → ℝ) (c : ℝ) : 𝔼[fun i => f i - c] = 𝔼[f] - c := by
  rw [𝔼_sub', 𝔼_const]

/-- Expectation of an affine transformation `a + b * f`. -/
lemma 𝔼_affine [Nonempty ι] (a b : ℝ) (f : ι → ℝ) :
    𝔼[fun i => a + b * f i] = a + b * 𝔼[f] := by
  rw [𝔼_add', 𝔼_const, 𝔼_const_mul]

/-- The deviations from the mean average to zero. -/
lemma 𝔼_sub_self (f : ι → ℝ) : 𝔼[fun i => f i - 𝔼[f]] = 0 := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [𝔼]
  · rw [𝔼_sub_const, sub_self]

/-! ## Covariance and variance -/

/-- `Cov` in the `E[fg] - E[f]E[g]` form the derivations use. -/
lemma Cov_eq_sub (f g : ι → ℝ) : Cov f g = 𝔼[fun i => f i * g i] - 𝔼[f] * 𝔼[g] := by
  have h : (fun i => (f i - 𝔼[f]) * (g i - 𝔼[g])) =
      fun i => (f i * g i - 𝔼[g] * f i) - 𝔼[f] * (g i - 𝔼[g]) := by
    funext i; ring
  rw [Cov, h, 𝔼_sub', 𝔼_sub', 𝔼_const_mul, 𝔼_const_mul, 𝔼_sub_self]
  ring

/-- Covariance is symmetric: `Cov[f, g] = Cov[g, f]`. -/
lemma Cov_comm (f g : ι → ℝ) : Cov f g = Cov g f :=
  congrArg 𝔼 (funext fun _ => mul_comm _ _)

/-- The covariance of a variable with itself is its variance. -/
lemma Cov_self (f : ι → ℝ) : Cov f f = Var[f] := by simp only [Cov, Var, sq]

/-- Covariance as expected product with deviation from the mean. -/
lemma Cov_eq_𝔼_mul_sub (f g : ι → ℝ) : Cov f g = 𝔼[fun i => g i * (f i - 𝔼[f])] := by
  have h : (fun i => g i * (f i - 𝔼[f])) = fun i => f i * g i - 𝔼[f] * g i := by
    funext i; ring
  rw [h, 𝔼_sub', 𝔼_const_mul, Cov_eq_sub]

/-- Covariance is additive in its second argument: `Cov[f, g + h] = Cov[f, g] + Cov[f, h]`. -/
lemma Cov_add_right (f g h : ι → ℝ) : Cov f (g + h) = Cov f g + Cov f h := by
  simp only [Cov_eq_sub, Pi.add_apply, mul_add, 𝔼_add', 𝔼_add]
  ring

/-- Pointwise additivity of covariance in its second argument. -/
lemma Cov_add_right' (f g h : ι → ℝ) : Cov f (fun i => g i + h i) = Cov f g + Cov f h :=
  Cov_add_right f g h

/-- Covariance is additive in its first argument: `Cov[f + h, g] = Cov[f, g] + Cov[h, g]`. -/
lemma Cov_add_left (f h g : ι → ℝ) : Cov (f + h) g = Cov f g + Cov h g := by
  rw [Cov_comm, Cov_add_right, Cov_comm g f, Cov_comm g h]

/-- Pointwise additivity of covariance in its first argument. -/
lemma Cov_add_left' (f h g : ι → ℝ) : Cov (fun i => f i + h i) g = Cov f g + Cov h g :=
  Cov_add_left f h g

/-- Covariance is linear in its second argument when scaled by a constant:
    `Cov[f, fun i => c * g i] = c * Cov[f, g]`. -/
lemma Cov_const_mul_right (f : ι → ℝ) (c : ℝ) (g : ι → ℝ) :
    Cov f (fun i => c * g i) = c * Cov f g := by
  simp only [Cov_eq_sub, mul_left_comm _ c, 𝔼_const_mul]
  ring

/-- Covariance is linear in its first argument when scaled by a constant. -/
lemma Cov_const_mul_left (c : ℝ) (f g : ι → ℝ) :
    Cov (fun i => c * f i) g = c * Cov f g := by
  rw [Cov_comm, Cov_const_mul_right, Cov_comm]

/-- Covariance is subtractive in its second argument: `Cov[f, g - h] = Cov[f, g] - Cov[f, h]`. -/
lemma Cov_sub_right (f g h : ι → ℝ) : Cov f (g - h) = Cov f g - Cov f h := by
  simp only [Cov_eq_sub, Pi.sub_apply, mul_sub, 𝔼_sub', 𝔼_sub]
  ring

/-- Pointwise subtractivity of covariance in its second argument. -/
lemma Cov_sub_right' (f g h : ι → ℝ) : Cov f (fun i => g i - h i) = Cov f g - Cov f h :=
  Cov_sub_right f g h

/-- Covariance is subtractive in its first argument. -/
lemma Cov_sub_left (f h g : ι → ℝ) : Cov (f - h) g = Cov f g - Cov h g := by
  rw [Cov_comm, Cov_sub_right, Cov_comm g f, Cov_comm g h]

/-- Pointwise subtractivity of covariance in its first argument. -/
lemma Cov_sub_left' (f h g : ι → ℝ) : Cov (fun i => f i - h i) g = Cov f g - Cov h g :=
  Cov_sub_left f h g

/-- Covariance with a constant on the right is zero. -/
lemma Cov_const_right (f : ι → ℝ) (c : ℝ) : Cov f (fun _ : ι => c) = 0 := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [Cov, 𝔼]
  · simp [Cov, 𝔼_const]

/-- Covariance with a constant on the left is zero. -/
lemma Cov_const_left (c : ℝ) (f : ι → ℝ) : Cov (fun _ : ι => c) f = 0 := by
  rw [Cov_comm, Cov_const_right]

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

/-- Covariance with a finite sum of traits in the second argument. -/
lemma Cov_finsetSum_right {κ : Type*} (f : ι → ℝ) (s : Finset κ) (g : κ → ι → ℝ) :
    Cov f (fun i => ∑ k ∈ s, g k i) = ∑ k ∈ s, Cov f (g k) := by
  simp only [Cov_eq_sub, Finset.mul_sum, 𝔼_finsetSum, Finset.sum_sub_distrib]

/-- Covariance with a finite sum of traits in the first argument. -/
lemma Cov_finsetSum_left {κ : Type*} (s : Finset κ) (f : κ → ι → ℝ) (g : ι → ℝ) :
    Cov (fun i => ∑ k ∈ s, f k i) g = ∑ k ∈ s, Cov (f k) g := by
  simp only [Cov_comm _ g, Cov_finsetSum_right]

/-- Variance is never negative: it is an average of squares. -/
theorem Var_nonneg (f : ι → ℝ) : 0 ≤ Var[f] := 𝔼_nonneg fun _ => sq_nonneg _

/-- Variance of a sum: `Var[f + g] = Var[f] + Var[g] + 2·Cov[f, g]`. -/
lemma Var_add (f g : ι → ℝ) : Var[f + g] = Var[f] + Var[g] + 2 * Cov f g := by
  simp only [← Cov_self, Cov_add_left, Cov_add_right, Cov_comm g f]
  ring

/-- Pointwise variance of a sum. -/
lemma Var_add' (f g : ι → ℝ) : Var[fun i => f i + g i] = Var[f] + Var[g] + 2 * Cov f g :=
  Var_add f g

/-- Variance of a difference: `Var[f - g] = Var[f] + Var[g] - 2·Cov[f, g]`. -/
lemma Var_sub (f g : ι → ℝ) : Var[f - g] = Var[f] + Var[g] - 2 * Cov f g := by
  simp only [← Cov_self, Cov_sub_left, Cov_sub_right, Cov_comm g f]
  ring

/-- Pointwise variance of a difference. -/
lemma Var_sub' (f g : ι → ℝ) : Var[fun i => f i - g i] = Var[f] + Var[g] - 2 * Cov f g :=
  Var_sub f g

/-- Scaling every member by `c` scales the variance by `c²`. -/
lemma Var_const_mul (c : ℝ) (f : ι → ℝ) : Var[fun i => c * f i] = c ^ 2 * Var[f] := by
  simp only [← Cov_self, Cov_const_mul_right, Cov_const_mul_left]
  ring

/-- A constant has no variance. -/
lemma Var_const (c : ℝ) : Var[fun _ : ι => c] = 0 := by rw [← Cov_self, Cov_const_right]

/-- Shifting every member by `c` leaves the variance alone. -/
lemma Var_add_const (f : ι → ℝ) (c : ℝ) : Var[fun i => f i + c] = Var[f] := by
  rw [Var_add', Var_const, Cov_const_right]
  ring

/-- Subtracting a constant leaves the variance alone. -/
lemma Var_sub_const (f : ι → ℝ) (c : ℝ) : Var[fun i => f i - c] = Var[f] := by
  rw [Var_sub', Var_const, Cov_const_right]
  ring

/-- Variance of an affine transformation `a + b * f` is `b² * Var[f]`. -/
lemma Var_affine (a b : ℝ) (f : ι → ℝ) : Var[fun i => a + b * f i] = b ^ 2 * Var[f] := by
  simp only [add_comm a, Var_add_const, Var_const_mul]

/-- The variance of a finite sum of traits is the sum of all the covariances between them. -/
lemma Var_finsetSum {κ : Type*} (s : Finset κ) (f : κ → ι → ℝ) :
    Var[fun i => ∑ k ∈ s, f k i] = ∑ j ∈ s, ∑ k ∈ s, Cov[f j, f k] := by
  simp only [← Cov_self, Cov_finsetSum_right, Cov_finsetSum_left]
  exact Finset.sum_comm

/-- The variance of a finite sum of pairwise uncorrelated traits is the sum of their variances. -/
lemma Var_finsetSum_of_uncorrelated {κ : Type*} {s : Finset κ} {f : κ → ι → ℝ}
    (h : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → Cov[f j, f k] = 0) :
    Var[fun i => ∑ k ∈ s, f k i] = ∑ k ∈ s, Var[f k] := by
  rw [Var_finsetSum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_eq_single_of_mem j hj fun k hk hkj => h j hj k hk hkj.symm, Cov_self]

/-- The variance from the first two raw moments: `Var[z] = E[z²] - E[z]²`. -/
lemma Var_eq_𝔼_sq_sub (z : ι → ℝ) : Var[z] = 𝔼[fun i => z i ^ 2] - 𝔼[z] ^ 2 := by
  simp only [← Cov_self, Cov_eq_sub, sq]

/-! ## Deviations from a target -/

/-- Mean cross-product of deviations from constants `a` and `b`. -/
lemma 𝔼_mul_sub_const [Nonempty ι] (f g : ι → ℝ) (a b : ℝ) :
    𝔼[fun i => (f i - a) * (g i - b)] = Cov f g + (𝔼[f] - a) * (𝔼[g] - b) := by
  have h : (fun i => (f i - a) * (g i - b))
      = fun i => (f i * g i - a * g i) + (-b * f i + a * b) := by
    funext i; ring
  rw [h, 𝔼_add', 𝔼_sub', 𝔼_add', 𝔼_const_mul, 𝔼_const_mul, 𝔼_const, Cov_eq_sub]
  ring

/-- Mean squared deviation from a constant `c`: `E[(f - c)²] = Var[f] + (E[f] - c)²`. -/
lemma 𝔼_sq_sub_const [Nonempty ι] (f : ι → ℝ) (c : ℝ) :
    𝔼[fun i => (f i - c) ^ 2] = Var[f] + (𝔼[f] - c) ^ 2 := by
  have h := 𝔼_mul_sub_const f f c c
  simp only [← sq, Cov_self] at h
  exact h

/-! ## The population and its members -/

/-- Somebody sits at or below the average. -/
lemma exists_le_𝔼 [Nonempty ι] (f : ι → ℝ) : ∃ i, f i ≤ 𝔼[f] := by
  have h : ∑ i, f i ≤ ∑ _i : ι, 𝔼[f] := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, 𝔼_eq_sum,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h
  exact ⟨i, hi⟩

/-- Somebody sits at or above the average. -/
lemma exists_𝔼_le [Nonempty ι] (f : ι → ℝ) : ∃ i, 𝔼[f] ≤ f i := by
  obtain ⟨i, hi⟩ := exists_le_𝔼 (-f)
  exact ⟨i, neg_le_neg_iff.mp (hi.trans_eq (𝔼_neg f))⟩

/-- If every member is at least `c`, so is the average. -/
lemma le_𝔼_of_forall_le [Nonempty ι] {f : ι → ℝ} {c : ℝ} (h : ∀ i, c ≤ f i) : c ≤ 𝔼[f] :=
  (𝔼_const c).symm.trans_le (𝔼_mono h)

/-- If every member is at most `c`, so is the average. -/
lemma 𝔼_le_of_forall_le [Nonempty ι] {f : ι → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) : 𝔼[f] ≤ c :=
  (𝔼_mono h).trans_eq (𝔼_const c)

/-- If every member is non-negative and at least one is strictly positive, the average is
    strictly positive. -/
lemma 𝔼_pos_of_nonneg {f : ι → ℝ} (h0 : ∀ i, 0 ≤ f i) (hpos : ∃ i, 0 < f i) : 0 < 𝔼[f] := by
  obtain ⟨i₀, hi₀⟩ := hpos
  exact div_pos (Finset.sum_pos' (fun i _ => h0 i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩)
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i₀⟩))

/-- A trait with no variance takes the same value, its mean, in every member. -/
lemma eq_𝔼_of_Var_eq_zero {f : ι → ℝ} (h : Var[f] = 0) (i : ι) : f i = 𝔼[f] := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  rw [Var, 𝔼_eq_sum, div_eq_zero_iff, or_iff_left hN.ne'] at h
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (f j - 𝔼[f]))).1 h i
    (Finset.mem_univ i)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- A trait with no variance covaries with nothing. -/
lemma Cov_eq_zero_of_Var_eq_zero (g : ι → ℝ) {f : ι → ℝ} (h : Var[f] = 0) : Cov g f = 0 := by
  rw [show f = fun _ => 𝔼[f] from funext (eq_𝔼_of_Var_eq_zero h), Cov_const_right]

/-! ## Moments, Jensen and Chebyshev -/

/-- Third central moment `μ₃ = E[(z - z̄)³]` (zero for any symmetric distribution). -/
noncomputable def thirdCentralMoment (z : ι → ℝ) : ℝ := 𝔼[fun i => (z i - 𝔼[z]) ^ 3]

/-- `Cov[(z - z̄)², z] = μ₃`. -/
theorem Cov_sq_sub_𝔼 (z : ι → ℝ) :
    Cov[fun i => (z i - 𝔼[z]) ^ 2, z] = thirdCentralMoment z := by
  rw [← Cov_sub_const_right _ z 𝔼[z], Cov_eq_sub, 𝔼_sub_self, mul_zero, sub_zero]
  rfl

/-- Jensen's inequality for the exponential, from its tangent line at the mean. -/
theorem exp_𝔼_le_𝔼_exp [Nonempty ι] (f : ι → ℝ) :
    Real.exp 𝔼[f] ≤ 𝔼[fun i => Real.exp (f i)] := by
  have h : ∀ i, Real.exp 𝔼[f] + Real.exp 𝔼[f] * (f i - 𝔼[f]) ≤ Real.exp (f i) := fun i => by
    have := Real.add_one_le_exp (f i - 𝔼[f])
    calc Real.exp 𝔼[f] + Real.exp 𝔼[f] * (f i - 𝔼[f])
        = Real.exp 𝔼[f] * (f i - 𝔼[f] + 1) := by ring
      _ ≤ Real.exp 𝔼[f] * Real.exp (f i - 𝔼[f]) :=
          mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      _ = Real.exp (f i) := by rw [← Real.exp_add]; ring_nf
  calc Real.exp 𝔼[f]
      = 𝔼[fun i => Real.exp 𝔼[f] + Real.exp 𝔼[f] * (f i - 𝔼[f])] := by
        rw [𝔼_affine, 𝔼_sub_self, mul_zero, add_zero]
    _ ≤ 𝔼[fun i => Real.exp (f i)] := 𝔼_mono h

/-- Quantities that vary in the same direction covary non-negatively (Chebyshev's sum
    inequality). -/
theorem Cov_nonneg_of_monovary {x y : ι → ℝ} (h : Monovary x y) : 0 ≤ Cov[x, y] := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Cov, 𝔼]
  have hcheb := h.sum_mul_sum_le_card_mul_sum
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [Cov_eq_sub, 𝔼_eq_sum, 𝔼_eq_sum, 𝔼_eq_sum, sub_nonneg, div_mul_div_comm,
    div_le_div_iff₀ (by positivity) hN]
  nlinarith [mul_le_mul_of_nonneg_right hcheb hN.le]

/-- Quantities that vary in opposite directions covary non-positively. -/
theorem Cov_nonpos_of_antivary {x y : ι → ℝ} (h : Antivary x y) : Cov[x, y] ≤ 0 := by
  have h' := Cov_nonneg_of_monovary (h.neg_right)
  rw [show (-y) = fun i => (-1 : ℝ) * y i from funext fun i => (neg_one_mul (y i)).symm,
    Cov_const_mul_right] at h'
  linarith

/-! ## Statistics over a finite set of individuals -/

section FinsetStatistics

variable {κ : Type*}

/-- The mean of `f` over the finite set `A` (`0` over the empty set). -/
noncomputable def meanOn (A : Finset κ) (f : κ → ℝ) : ℝ :=
  (∑ i ∈ A, f i) / A.card

/-- The covariance of `f` and `g` over the finite set `A`. -/
noncomputable def covOn (A : Finset κ) (f g : κ → ℝ) : ℝ :=
  meanOn A (fun i => f i * g i) - meanOn A f * meanOn A g

/-- The mean over all the individuals is the expectation over the population. -/
lemma meanOn_univ (f : ι → ℝ) : meanOn Finset.univ f = 𝔼[f] := by
  rw [meanOn, 𝔼_eq_sum, Finset.card_univ]

/-- The covariance over all the individuals is the covariance over the population. -/
lemma covOn_univ (f g : ι → ℝ) : covOn Finset.univ f g = Cov[f, g] := by
  rw [covOn, meanOn_univ, meanOn_univ, meanOn_univ, Cov_eq_sub]

end FinsetStatistics

/-! ## Between and within classes -/

section Classes

variable {κ : Type*} [DecidableEq κ]

/-- The mean of `f` over the class of each member of the population, where `c i` is the class of
    member `i`: what the members of a class share. -/
noncomputable def classMean (c : ι → κ) (f : ι → ℝ) : ι → ℝ :=
  fun i => meanOn {j | c j = c i} f

/-- The members of a class have the same class mean. -/
theorem classMean_congr {c : ι → κ} (f : ι → ℝ) {i j : ι} (h : c i = c j) :
    classMean c f i = classMean c f j := by
  simp only [classMean, h]

/-- The class means of a sum are the sums of the class means. -/
theorem classMean_add (c : ι → κ) (f g : ι → ℝ) :
    classMean c (f + g) = classMean c f + classMean c g := by
  funext i
  simp only [classMean, meanOn, Pi.add_apply, Finset.sum_add_distrib, add_div]

/-- No class is empty: it holds at least the member it is the class of. -/
private theorem card_class_ne_zero (c : ι → κ) (i : ι) :
    ((Finset.univ.filter fun j => c j = c i).card : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i, by simp⟩).ne'

/-- A variable that is the same for all the members of each class is its own class mean. -/
theorem classMean_eq_self {c : ι → κ} {g : ι → ℝ} (hg : ∀ i j, c i = c j → g i = g j) :
    classMean c g = g := by
  funext i
  rw [classMean, meanOn, Finset.sum_congr rfl fun j hj => hg j i (Finset.mem_filter.mp hj).2,
    Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (card_class_ne_zero c i)]

/-- In a sum over the population weighted by a variable `g` that is the same within each class,
    any variable can be replaced by its class means. -/
theorem sum_mul_classMean {c : ι → κ} {g : ι → ℝ} (hg : ∀ i j, c i = c j → g i = g j)
    (f : ι → ℝ) : ∑ i, g i * classMean c f i = ∑ i, g i * f i := by
  -- Each member `j` counts once for every member `i` of its class, divided by the class size.
  have hterm : ∀ i, g i * classMean c f i =
      ∑ j, if c j = c i then g j * f j / (Finset.univ.filter fun k => c k = c j).card else 0 :=
    fun i => by
      rw [classMean, meanOn, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rw [hg j i h, h]
      · rfl
  simp only [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    Finset.filter_congr fun _ _ => eq_comm, mul_div_cancel₀ _ (card_class_ne_zero c j)]

/-- The mean of the class means is the mean. -/
theorem 𝔼_classMean (c : ι → κ) (f : ι → ℝ) : 𝔼[classMean c f] = 𝔼[f] := by
  have h := sum_mul_classMean (c := c) (g := fun _ => 1) (fun _ _ _ => rfl) f
  simp only [one_mul] at h
  rw [𝔼_eq_sum, 𝔼_eq_sum, h]

/-- A variable that is the same within each class covaries with another as with its class
    means. -/
theorem Cov_classMean {c : ι → κ} {g : ι → ℝ} (hg : ∀ i j, c i = c j → g i = g j) (f : ι → ℝ) :
    Cov[g, classMean c f] = Cov[g, f] := by
  rw [Cov_eq_sub, Cov_eq_sub, 𝔼_classMean, 𝔼_eq_sum, 𝔼_eq_sum (fun i => g i * f i),
    sum_mul_classMean hg]

/-- What varies between classes is uncorrelated with what varies within them, for any two
    variables. -/
theorem Cov_classMean_sub_classMean (c : ι → κ) (g f : ι → ℝ) :
    Cov[classMean c g, f - classMean c f] = 0 := by
  rw [Cov_sub_right, Cov_classMean (fun _ _ h => classMean_congr g h), sub_self]

/-- A variable covaries with its class means as they vary among themselves. -/
theorem Cov_classMean_self (c : ι → κ) (f : ι → ℝ) :
    Cov[classMean c f, f] = Var[classMean c f] := by
  rw [← Cov_classMean (fun _ _ h => classMean_congr f h), Cov_self]

/-- **The law of total covariance.** The covariance of two variables is the covariance between
    classes, that of their class means, plus the covariance within classes, that of the
    deviations from them, whatever the classes and their sizes. -/
theorem Cov_eq_Cov_classMean_add (c : ι → κ) (f g : ι → ℝ) :
    Cov[f, g] =
      Cov[classMean c f, classMean c g] + Cov[f - classMean c f, g - classMean c g] := by
  have h := Cov_classMean_sub_classMean c g f
  rw [Cov_comm] at h
  rw [Cov_sub_right (f - classMean c f), h, sub_zero, Cov_sub_left,
    Cov_classMean fun _ _ h => classMean_congr f h]
  ring

/-- **The law of total variance.** The variance is the variance between classes, that of the class
    means, plus the variance within classes, that of the deviations from them. -/
theorem Var_eq_Var_classMean_add (c : ι → κ) (f : ι → ℝ) :
    Var[f] = Var[classMean c f] + Var[f - classMean c f] := by
  simp only [← Cov_self]
  exact Cov_eq_Cov_classMean_add c f f

end Classes

/-! ## Pairs drawn from two populations -/

section Pairs

variable {κ : Type*} [Fintype κ]

/-- Over all the pairs with one member in each of two populations, a value of the first member has
    the mean that it has in its population. -/
theorem 𝔼_fst [Nonempty κ] (f : ι → ℝ) : 𝔼[fun p : ι × κ => f p.1] = 𝔼[f] := by
  have h : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [𝔼_eq_sum, 𝔼_eq_sum, Fintype.sum_prod_type, Fintype.card_prod]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_mul]
  rw [mul_comm (Fintype.card ι : ℝ), mul_div_mul_left _ _ h]

/-- The same for a value of the second member. -/
theorem 𝔼_snd [Nonempty ι] (g : κ → ℝ) : 𝔼[fun p : ι × κ => g p.2] = 𝔼[g] := by
  have h : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [𝔼_eq_sum, 𝔼_eq_sum, Fintype.sum_prod_type, Fintype.card_prod]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
  rw [mul_div_mul_left _ _ h]

/-- Two values of the first member covary as they do in its population. -/
theorem Cov_fst_fst [Nonempty κ] (f g : ι → ℝ) :
    Cov[fun p : ι × κ => f p.1, fun p => g p.1] = Cov[f, g] := by
  rw [Cov_eq_sub, 𝔼_fst fun i => f i * g i, 𝔼_fst, 𝔼_fst, Cov_eq_sub]

/-- Two values of the second member covary as they do in its population. -/
theorem Cov_snd_snd [Nonempty ι] (f g : κ → ℝ) :
    Cov[fun p : ι × κ => f p.2, fun p => g p.2] = Cov[f, g] := by
  rw [Cov_eq_sub, 𝔼_snd fun i => f i * g i, 𝔼_snd, 𝔼_snd, Cov_eq_sub]

/-- When every pair is as likely as any other, a value of the first member and a value of the
    second do not covary. -/
theorem Cov_fst_snd [Nonempty ι] [Nonempty κ] (f : ι → ℝ) (g : κ → ℝ) :
    Cov[fun p : ι × κ => f p.1, fun p => g p.2] = 0 := by
  have h : 𝔼[fun p : ι × κ => f p.1 * g p.2] = 𝔼[f] * 𝔼[g] := by
    rw [𝔼_eq_sum, 𝔼_eq_sum, 𝔼_eq_sum, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
      div_mul_div_comm, Finset.sum_mul_sum]
  rw [Cov_eq_sub, h, 𝔼_fst, 𝔼_snd, sub_self]

end Pairs

/-! ## In Mathlib's measure theory -/

section Measure

open MeasureTheory

-- We cannot `open ProbabilityTheory`: its scoped `𝔼[X]` notation (for the volume measure)
-- would collide with ours, so the names we need are opened one by one.
open ProbabilityTheory (covariance variance covariance_self)

/-- The uniform measure over a finite population where every individual weighs `1/N`
    (the zero measure when the population is empty). -/
noncomputable def pop (ι : Type*) [Fintype ι] [MeasurableSpace ι] : Measure ι :=
  Measure.uniformOfFinset Finset.univ

variable [MeasurableSpace ι]

/-- The population's total mass: `1` if it has members, `0` if it is empty. -/
lemma pop_univ : pop ι Set.univ = (Fintype.card ι : ENNReal) * (Fintype.card ι : ENNReal)⁻¹ := by
  simp [pop, Measure.uniformOfFinset]

instance [Nonempty ι] : IsProbabilityMeasure (pop ι) :=
  ⟨by rw [pop_univ]; exact ENNReal.mul_inv_cancel (by simp) (by simp)⟩

variable [DiscreteMeasurableSpace ι]

/-- The expectation is the integral under the uniform measure on the population. -/
theorem 𝔼_eq_integral (f : ι → ℝ) : 𝔼[f] = ∫ i, f i ∂(pop ι) := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [𝔼, integral_of_isEmpty]
  · rw [pop, Measure.uniformOfFinset,
      integral_finsetSum_measure fun _ _ => Integrable.of_finite.smul_measure (by simp)]
    simp [𝔼, div_eq_inv_mul, Finset.mul_sum]

/-- The covariance is Mathlib's, under the uniform measure on the population. -/
theorem Cov_eq_covariance (f g : ι → ℝ) : Cov[f, g] = covariance f g (pop ι) := by
  simp only [Cov, 𝔼_eq_integral, covariance]

/-- The variance is Mathlib's, under the uniform measure on the population. -/
theorem Var_eq_variance (f : ι → ℝ) : Var[f] = variance f (pop ι) := by
  rw [← Cov_self, Cov_eq_covariance, covariance_self Measurable.of_discrete.aemeasurable]

end Measure
