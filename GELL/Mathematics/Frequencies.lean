module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import GELL.Mathematics.PopStatistics

@[expose] public section

/-!
# Frequency vectors and finite distributions

Simpson's concentration `∑ p²` (Simpson 1949), cosine similarity, and finite probability
distributions (`FreqDist`) with weighted expectation, variance, and pooling. Used by `AlleleFreq`
and `GeneDiversity` for homozygosity, Nei's genetic identity, and subdivided-population diversity.

## References

* Simpson, E. H. (1949). Measurement of diversity. *Nature* 163, 688.
-/

open Real

variable {R : Type*} [Fintype R]

/-! ## Concentration -/

/-- Simpson's concentration `∑ p²`: probability that two independent draws fall in the same
    category (Simpson 1949). -/
def concentration (p : R → ℝ) : ℝ := ∑ r, p r ^ 2

theorem concentration_nonneg (p : R → ℝ) : 0 ≤ concentration p :=
  Finset.sum_nonneg fun r _ => sq_nonneg (p r)

/-- A distribution is at most fully concentrated. -/
theorem concentration_le_one {p : R → ℝ} (hp : ∀ r, 0 ≤ p r) (hsum : ∑ r, p r = 1) :
    concentration p ≤ 1 := by
  have hle : ∀ r, p r ≤ 1 := fun r =>
    hsum ▸ Finset.single_le_sum (fun s _ => hp s) (Finset.mem_univ r)
  calc concentration p = ∑ r, p r * p r := by simp [concentration, sq]
    _ ≤ ∑ r, p r * 1 := Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hle r) (hp r)
    _ = 1 := by simp [hsum]

/-- A distribution over `n` categories is at least as concentrated as the uniform one: by
    Cauchy–Schwarz, `1 = (∑ p)² ≤ n · ∑ p²`. -/
theorem one_le_card_mul_concentration {p : R → ℝ} (hsum : ∑ r, p r = 1) :
    1 ≤ Fintype.card R * concentration p := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := p)
  rwa [hsum, one_pow, Finset.card_univ] at h

/-- A distribution has positive concentration: something is used. -/
theorem concentration_pos {p : R → ℝ} (hsum : ∑ r, p r = 1) : 0 < concentration p := by
  have h := one_le_card_mul_concentration hsum
  rcases (concentration_nonneg p).lt_or_eq with h0 | h0
  · exact h0
  · rw [← h0, mul_zero] at h; linarith

/-! ## Cosine similarity -/

/-- The cosine of the angle between two frequency vectors: `∑ pq / √(∑ p² · ∑ q²)`. -/
noncomputable def cosineSimilarity (p q : R → ℝ) : ℝ :=
  (∑ r, p r * q r) / √(concentration p * concentration q)

theorem cosineSimilarity_comm (p q : R → ℝ) : cosineSimilarity p q = cosineSimilarity q p := by
  simp only [cosineSimilarity, mul_comm (p _), mul_comm (concentration p)]

/-- A vector is perfectly similar to itself (unless it is zero). -/
theorem cosineSimilarity_self {p : R → ℝ} (hp : concentration p ≠ 0) :
    cosineSimilarity p p = 1 := by
  rw [cosineSimilarity, sqrt_mul_self (concentration_nonneg p)]
  simp only [← sq]
  exact div_self hp

/-- Similarity never exceeds one: this is Cauchy–Schwarz. -/
theorem cosineSimilarity_le_one (p q : R → ℝ) : cosineSimilarity p q ≤ 1 := by
  have hcs : (∑ r, p r * q r) ^ 2 ≤ concentration p * concentration q :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p q
  have hle : ∑ r, p r * q r ≤ √(concentration p * concentration q) :=
    (le_abs_self _).trans (by rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt hcs)
  exact div_le_one_of_le₀ hle (sqrt_nonneg _)

/-- Similarity between two non-negative vectors is non-negative. -/
theorem cosineSimilarity_nonneg {p q : R → ℝ} (hp : ∀ r, 0 ≤ p r) (hq : ∀ r, 0 ≤ q r) :
    0 ≤ cosineSimilarity p q :=
  div_nonneg (Finset.sum_nonneg fun r _ => mul_nonneg (hp r) (hq r)) (sqrt_nonneg _)

/-- Similarity ignores scale, so it can be computed from raw counts as well as from
    proportions. -/
theorem cosineSimilarity_smul_left {p q : R → ℝ} {c : ℝ} (hc : 0 < c) :
    cosineSimilarity (fun r => c * p r) q = cosineSimilarity p q := by
  have hcp : concentration (fun r => c * p r) = c ^ 2 * concentration p := by
    simp [concentration, mul_pow, Finset.mul_sum]
  rw [cosineSimilarity, cosineSimilarity, hcp, mul_assoc, sqrt_mul (sq_nonneg c),
    sqrt_sq hc.le]
  simp only [mul_assoc, ← Finset.mul_sum]
  rcases eq_or_ne (√(concentration p * concentration q)) 0 with h | h
  · simp [h]
  · field_simp

/-- The squared similarity is the product of the two one-sided regressions of one vector on
    the other, `(∑pq/∑p²)·(∑pq/∑q²)`. -/
theorem cosineSimilarity_sq {p q : R → ℝ} (hp : concentration p ≠ 0) (hq : concentration q ≠ 0) :
    cosineSimilarity p q ^ 2 =
      ((∑ r, p r * q r) / concentration p) * ((∑ r, p r * q r) / concentration q) := by
  have hp0 := (concentration_nonneg p).lt_of_ne' hp
  have hq0 := (concentration_nonneg q).lt_of_ne' hq
  rw [cosineSimilarity, div_pow, sq_sqrt (mul_nonneg hp0.le hq0.le)]
  field_simp

/-- Normalized squared Euclidean distance between unit-norm vectors equals `2(1 - cos θ)`. -/
theorem sum_sq_div_sqrt_concentration {p q : R → ℝ}
    (hp : concentration p ≠ 0) (hq : concentration q ≠ 0) :
    ∑ r, (p r / √(concentration p) - q r / √(concentration q)) ^ 2 =
      2 * (1 - cosineSimilarity p q) := by
  have cp0 : 0 < concentration p := (concentration_nonneg p).lt_of_ne' hp
  have cq0 : 0 < concentration q := (concentration_nonneg q).lt_of_ne' hq
  have hsp : √(concentration p) ≠ 0 := (sqrt_pos.2 cp0).ne'
  have hsq : √(concentration q) ≠ 0 := (sqrt_pos.2 cq0).ne'
  have hterm : ∀ r, (p r / √(concentration p) - q r / √(concentration q)) ^ 2
      = p r ^ 2 / concentration p + q r ^ 2 / concentration q
          - 2 * (p r * q r) / √(concentration p * concentration q) := fun r => by
    rw [sqrt_mul cp0.le, sub_sq, div_pow, div_pow, sq_sqrt cp0.le, sq_sqrt cq0.le]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.mul_sum]
  unfold cosineSimilarity concentration
  have hp1 : (∑ r, p r ^ 2) / ∑ r, p r ^ 2 = 1 := div_self hp
  have hq1 : (∑ r, q r ^ 2) / ∑ r, q r ^ 2 = 1 := div_self hq
  rw [hp1, hq1]
  ring

/-- Two normalized distributions have cosine similarity `1` if and only if they are equal. -/
theorem cosineSimilarity_eq_one_iff {p q : R → ℝ}
    (hp_sum : ∑ r, p r = 1) (hq_sum : ∑ r, q r = 1) :
    cosineSimilarity p q = 1 ↔ p = q := by
  have cp0 := concentration_pos hp_sum
  have cq0 := concentration_pos hq_sum
  constructor
  · intro h1
    have hsum0 : ∑ r, (p r / √(concentration p) - q r / √(concentration q)) ^ 2 = 0 := by
      rw [sum_sq_div_sqrt_concentration cp0.ne' cq0.ne', h1, sub_self, mul_zero]
    have hall : ∀ r, p r / √(concentration p) = q r / √(concentration q) := fun r => by
      have hr := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => sq_nonneg _)).1 hsum0 r
        (Finset.mem_univ r)
      exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hr)
    have htot : (∑ r, p r) / √(concentration p) = (∑ r, q r) / √(concentration q) := by
      simp_rw [Finset.sum_div, hall]
    rw [hp_sum, hq_sum] at htot
    have hsc : √(concentration p) = √(concentration q) := by
      rw [one_div, one_div] at htot
      exact inv_inj.1 htot
    funext r
    have hr := hall r
    rw [hsc] at hr
    exact (div_left_inj₀ (sqrt_pos.2 cq0).ne').1 hr
  · rintro rfl
    exact cosineSimilarity_self cp0.ne'

/-! ## Finite probability distributions and weighted pooling -/

/-- A probability distribution over a finite set of categories `R`. -/
@[ext] structure FreqDist (R : Type*) [Fintype R] where
  /-- Probability or share assigned to category `r`. -/
  prob : R → ℝ
  /-- Shares are non-negative. -/
  nonneg : ∀ r, 0 ≤ prob r
  /-- Shares sum to `1`. -/
  total : ∑ r, prob r = 1

namespace FreqDist

theorem le_one (p : FreqDist R) (r : R) : p.prob r ≤ 1 :=
  p.total ▸ Finset.single_le_sum (fun s _ => p.nonneg s) (Finset.mem_univ r)

theorem concentration_pos (p : FreqDist R) : 0 < _root_.concentration p.prob :=
  _root_.concentration_pos p.total

theorem concentration_le_one (p : FreqDist R) : _root_.concentration p.prob ≤ 1 :=
  _root_.concentration_le_one p.nonneg p.total

/-- Weighted expectation of `x` under `p`. -/
def expect (p : FreqDist R) (x : R → ℝ) : ℝ := ∑ r, p.prob r * x r

/-- Weighted variance of `x` under `p`. -/
def var (p : FreqDist R) (x : R → ℝ) : ℝ := ∑ r, p.prob r * (x r - p.expect x) ^ 2

/-- Weighted covariance of `x` and `y` under `p`. -/
def cov (p : FreqDist R) (x y : R → ℝ) : ℝ :=
  p.expect (fun r => x r * y r) - p.expect x * p.expect y

theorem expect_const (p : FreqDist R) (c : ℝ) : p.expect (fun _ => c) = c := by
  simp [expect, ← Finset.sum_mul, p.total]

theorem expect_add (p : FreqDist R) (x y : R → ℝ) :
    p.expect (fun r => x r + y r) = p.expect x + p.expect y := by
  simp [expect, mul_add, Finset.sum_add_distrib]

theorem expect_sub (p : FreqDist R) (x y : R → ℝ) :
    p.expect (fun r => x r - y r) = p.expect x - p.expect y := by
  simp [expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_const_mul (p : FreqDist R) (c : ℝ) (x : R → ℝ) :
    p.expect (fun r => c * x r) = c * p.expect x := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

theorem expect_finsetSum {κ : Type*} (p : FreqDist R) (s : Finset κ) (f : κ → R → ℝ) :
    p.expect (fun r => ∑ k ∈ s, f k r) = ∑ k ∈ s, p.expect (f k) := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_comm

theorem expect_nonneg {p : FreqDist R} {x : R → ℝ} (hx : ∀ r, 0 ≤ x r) : 0 ≤ p.expect x :=
  Finset.sum_nonneg fun r _ => mul_nonneg (p.nonneg r) (hx r)

theorem var_nonneg (p : FreqDist R) (x : R → ℝ) : 0 ≤ p.var x :=
  Finset.sum_nonneg fun r _ => mul_nonneg (p.nonneg r) (sq_nonneg _)

theorem var_eq (p : FreqDist R) (x : R → ℝ) :
    p.var x = p.expect (fun r => x r ^ 2) - p.expect x ^ 2 := by
  have h : ∀ r, p.prob r * (x r - p.expect x) ^ 2
      = p.prob r * x r ^ 2 - 2 * p.expect x * (p.prob r * x r) + p.expect x ^ 2 * p.prob r :=
    fun r => by ring
  simp only [var, h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, p.total]
  simp only [expect]
  ring

/-- Weighted pooling of a family of distributions `P k` with weights `w`. -/
def pool {κ : Type*} [Fintype κ] (w : FreqDist κ) (P : κ → FreqDist R) : FreqDist R where
  prob r := w.expect fun k => (P k).prob r
  nonneg r := w.expect_nonneg fun k => (P k).nonneg r
  total := by
    rw [← w.expect_finsetSum]
    simp only [FreqDist.total]
    exact w.expect_const 1

theorem expect_pool {κ : Type*} [Fintype κ] (w : FreqDist κ) (P : κ → FreqDist R) (x : R → ℝ) :
    (w.pool P).expect x = w.expect fun k => (P k).expect x := by
  simp only [expect, pool, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => by ring

/-- Weighted law of total variance for a pooled distribution. -/
theorem var_pool {κ : Type*} [Fintype κ] (w : FreqDist κ) (P : κ → FreqDist R) (x : R → ℝ) :
    (w.pool P).var x = w.expect (fun k => (P k).var x) + w.var (fun k => (P k).expect x) := by
  simp only [var_eq, expect_pool, expect_sub]
  ring

/-- Weighted mean concentration equals the concentration of the pooled distribution plus the
    sum of category-wise variances. -/
theorem expect_concentration_pool {κ : Type*} [Fintype κ] (w : FreqDist κ) (P : κ → FreqDist R) :
    w.expect (fun k => _root_.concentration (P k).prob) =
      _root_.concentration (w.pool P).prob + ∑ r, w.var (fun k => (P k).prob r) := by
  unfold _root_.concentration
  rw [w.expect_finsetSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [w.var_eq]
  simp only [pool]
  ring

/-- The uniform distribution on a nonempty finite type. -/
noncomputable def uniform (ι : Type*) [Fintype ι] [Nonempty ι] : FreqDist ι where
  prob _ := 1 / Fintype.card ι
  nonneg _ := by positivity
  total := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

theorem expect_uniform {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Nonempty ι] (f : ι → ℝ) : (uniform ι).expect f = 𝔼[f] := by
  simp only [expect, uniform, 𝔼_eq_sum, div_eq_inv_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem var_uniform {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Nonempty ι] (f : ι → ℝ) : (uniform ι).var f = Var[f] := by
  rw [var_eq, expect_uniform, expect_uniform, Var_eq_𝔼_sq_sub]

theorem cov_uniform {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Nonempty ι] (f g : ι → ℝ) : (uniform ι).cov f g = Cov[f, g] := by
  rw [cov, expect_uniform, expect_uniform, expect_uniform, Cov_eq_sub]

end FreqDist

/-! ## Pooling and the decomposition of concentration (uniform case) -/

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Nonempty ι]

/-- Mean concentration across a family of vectors equals the concentration of their mean plus
    the sum of component variances: `E[∑ p²] = ∑ (E p)² + ∑ Var p`. -/
theorem 𝔼_concentration (p : ι → R → ℝ) :
    𝔼[fun i => concentration (p i)] =
      concentration (fun r => 𝔼[fun i => p i r]) + ∑ r, Var[fun i => p i r] := by
  simp only [concentration, ← Finset.sum_add_distrib]
  rw [𝔼_finsetSum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Cov_self, Cov_eq_sub]
  simp only [sq]
  ring
