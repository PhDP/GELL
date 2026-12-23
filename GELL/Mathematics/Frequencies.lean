module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.UnitInterval
public import GELL.Mathematics.PopStatistics

@[expose] public section

/-!
# Frequency vectors and finite distributions

Simpson's concentration `∑ p²` (Simpson 1949), cosine similarity, and finite probability
distributions (`FreqDist`): frequencies of alleles, gametes and genotypes, with their weighted
expectation, variance and covariance.

Distributions are built from others: that of a certain outcome (`FreqDist.pure`), of a function of a
draw (`map`), of independent draws (`prod` for two, `pi` for any number), of a draw from one of
several distributions (`pool`, with `mix` and `midpoint` for two), and the one proportional to given
weights (`normalize`). Averages over each reduce to averages over what it was built from
(`expect_map`, `expect_prod`, `expect_pool`, `expect_mix`), and averages determine a distribution
(`ext_expect`), which is how equalities between distributions are proved.

## References

* Simpson, E. H. (1949). Measurement of diversity. *Nature* 163, 688.
-/

open Real

variable {R : Type*} [Fintype R]

/-! ## Concentration -/

/-- Simpson's concentration `∑ p²`: probability that two independent draws fall in the same
    category (Simpson 1949). -/
def concentration (p : R → ℝ) : ℝ := ∑ r, p r ^ 2

/-- A concentration is never negative. -/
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

/-- Cosine similarity is symmetric. -/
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

/-! ## Finite probability distributions -/

/-- A probability distribution over a finite set of categories `R`. -/
@[ext] structure FreqDist (R : Type*) [Fintype R] where
  /-- Probability or share assigned to category `r`. -/
  prob : R → ℝ
  /-- Shares are non-negative. -/
  nonneg : ∀ r, 0 ≤ prob r
  /-- Shares sum to `1`. -/
  total : ∑ r, prob r = 1

namespace FreqDist

/-- A distribution is read as the function that gives the share of each category. -/
instance : CoeFun (FreqDist R) fun _ => R → ℝ := ⟨FreqDist.prob⟩

/-- No category has more than the whole. -/
theorem le_one (p : FreqDist R) (r : R) : p.prob r ≤ 1 :=
  p.total ▸ Finset.single_le_sum (fun s _ => p.nonneg s) (Finset.mem_univ r)

/-- Every distribution gives a positive share to at least one category. -/
theorem exists_pos (p : FreqDist R) : ∃ r, 0 < p.prob r := by
  by_contra! h
  linarith [p.total, Finset.sum_nonpos (s := .univ) fun r _ => h r]

/-- A distribution has positive concentration. -/
theorem concentration_pos (p : FreqDist R) : 0 < _root_.concentration p.prob :=
  _root_.concentration_pos p.total

/-- A distribution is at most fully concentrated. -/
theorem concentration_le_one (p : FreqDist R) : _root_.concentration p.prob ≤ 1 :=
  _root_.concentration_le_one p.nonneg p.total

/-! ### Expectation, variance and covariance -/

/-- Weighted expectation of `x` under `p`. -/
def expect (p : FreqDist R) (x : R → ℝ) : ℝ := ∑ r, p.prob r * x r

/-- Weighted variance of `x` under `p`. -/
def var (p : FreqDist R) (x : R → ℝ) : ℝ := ∑ r, p.prob r * (x r - p.expect x) ^ 2

/-- Weighted covariance of `x` and `y` under `p`. -/
def cov (p : FreqDist R) (x y : R → ℝ) : ℝ :=
  p.expect (fun r => x r * y r) - p.expect x * p.expect y

/-- The expectation with the values written first, as sums over a distribution often are. -/
theorem expect_eq_sum_mul (p : FreqDist R) (x : R → ℝ) : p.expect x = ∑ r, x r * p.prob r :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The variance with the squared deviations written first. -/
theorem var_eq_sum_mul (p : FreqDist R) (x : R → ℝ) :
    p.var x = ∑ r, (x r - p.expect x) ^ 2 * p.prob r :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The expectation of a constant is that constant. -/
@[simp] theorem expect_const (p : FreqDist R) (c : ℝ) : p.expect (fun _ => c) = c := by
  simp [expect, ← Finset.sum_mul, p.total]

/-- The expectation of a sum is the sum of the expectations. -/
theorem expect_add (p : FreqDist R) (x y : R → ℝ) :
    p.expect (fun r => x r + y r) = p.expect x + p.expect y := by
  simp [expect, mul_add, Finset.sum_add_distrib]

/-- The expectation of a difference is the difference of the expectations. -/
theorem expect_sub (p : FreqDist R) (x y : R → ℝ) :
    p.expect (fun r => x r - y r) = p.expect x - p.expect y := by
  simp [expect, mul_sub, Finset.sum_sub_distrib]

/-- A constant factor comes out of the expectation. -/
theorem expect_const_mul (p : FreqDist R) (c : ℝ) (x : R → ℝ) :
    p.expect (fun r => c * x r) = c * p.expect x := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- A constant divisor comes out of the expectation. -/
theorem expect_div_const (p : FreqDist R) (x : R → ℝ) (c : ℝ) :
    p.expect (fun r => x r / c) = p.expect x / c := by
  simp only [div_eq_inv_mul, expect_const_mul]

/-- The expectation of a finite sum is the sum of the expectations. -/
theorem expect_finsetSum {κ : Type*} (p : FreqDist R) (s : Finset κ) (f : κ → R → ℝ) :
    p.expect (fun r => ∑ k ∈ s, f k r) = ∑ k ∈ s, p.expect (f k) := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_comm

/-- The expectation of a nonnegative variable is nonnegative. -/
theorem expect_nonneg {p : FreqDist R} {x : R → ℝ} (hx : ∀ r, 0 ≤ x r) : 0 ≤ p.expect x :=
  Finset.sum_nonneg fun r _ => mul_nonneg (p.nonneg r) (hx r)

/-- The expectation of an indicator is the total probability of the categories it marks. -/
theorem expect_ite (p : FreqDist R) (A : R → Prop) [DecidablePred A] :
    (p.expect fun r => if A r then 1 else 0) = ∑ r with A r, p.prob r := by
  simp [expect, Finset.sum_filter]

/-- The probability of a category is the expectation of its indicator. -/
theorem expect_ite_eq [DecidableEq R] (p : FreqDist R) (r : R) :
    p.expect (fun s => if s = r then 1 else 0) = p.prob r := by
  simp [expect]

/-- The probability of a category is the expectation of its indicator, with the equality in the
    other direction. -/
theorem expect_ite_eq' [DecidableEq R] (p : FreqDist R) (r : R) :
    p.expect (fun s => if r = s then 1 else 0) = p.prob r := by
  simp [expect]

/-- **Averages determine a distribution**: two distributions that give every variable the same
    expectation are equal. -/
theorem ext_expect {p q : FreqDist R} (h : ∀ x : R → ℝ, p.expect x = q.expect x) : p = q := by
  classical
  ext r
  rw [← p.expect_ite_eq, h, q.expect_ite_eq]

/-- A variance is never negative. -/
theorem var_nonneg (p : FreqDist R) (x : R → ℝ) : 0 ≤ p.var x :=
  Finset.sum_nonneg fun r _ => mul_nonneg (p.nonneg r) (sq_nonneg _)

/-- The variance is the mean square less the squared mean. -/
theorem var_eq (p : FreqDist R) (x : R → ℝ) :
    p.var x = p.expect (fun r => x r ^ 2) - p.expect x ^ 2 := by
  have h : ∀ r, p.prob r * (x r - p.expect x) ^ 2
      = p.prob r * x r ^ 2 - 2 * p.expect x * (p.prob r * x r) + p.expect x ^ 2 * p.prob r :=
    fun r => by ring
  simp only [var, h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, p.total]
  simp only [expect]
  ring

/-- The variance is the covariance of a variable with itself. -/
theorem cov_self (p : FreqDist R) (x : R → ℝ) : p.cov x x = p.var x := by
  rw [cov, var_eq]
  simp only [sq]

/-! ### A certain outcome -/

/-- The distribution of a certain outcome. -/
def pure [DecidableEq R] (r₀ : R) : FreqDist R where
  prob r := if r = r₀ then 1 else 0
  nonneg r := by split_ifs <;> norm_num
  total := by simp

/-- The average over a certain outcome is its value there. -/
@[simp] theorem expect_pure [DecidableEq R] (r₀ : R) (x : R → ℝ) : (pure r₀).expect x = x r₀ := by
  simp [expect, pure]

/-! ### A function of a draw -/

/-- The distribution of `f r` when `r` is drawn from `p`. -/
def map {S : Type*} [Fintype S] [DecidableEq S] (p : FreqDist R) (f : R → S) : FreqDist S where
  prob s := ∑ r, if f r = s then p.prob r else 0
  nonneg s := Finset.sum_nonneg fun r _ => by
    split_ifs
    · exact p.nonneg r
    · exact le_rfl
  total := by
    rw [Finset.sum_comm]
    simp [p.total]

/-- The probability of a value of `f` is the total probability of the draws that give it. -/
theorem map_prob {S : Type*} [Fintype S] [DecidableEq S] (p : FreqDist R) (f : R → S) (s : S) :
    (p.map f).prob s = ∑ r with f r = s, p.prob r :=
  (Finset.sum_filter _ _).symm

/-- Averaging over the distribution of `f r` is averaging the composition over `p`. -/
theorem expect_map {S : Type*} [Fintype S] [DecidableEq S] (p : FreqDist R) (f : R → S)
    (x : S → ℝ) : (p.map f).expect x = p.expect fun r => x (f r) := by
  simp only [expect, map, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- The variance over the distribution of `f r` is the variance of the composition over `p`. -/
theorem var_map {S : Type*} [Fintype S] [DecidableEq S] (p : FreqDist R) (f : R → S)
    (x : S → ℝ) : (p.map f).var x = p.var fun r => x (f r) := by
  simp only [var_eq, expect_map]

/-- The covariance over the distribution of `f r` is the covariance of the compositions over
    `p`. -/
theorem cov_map {S : Type*} [Fintype S] [DecidableEq S] (p : FreqDist R) (f : R → S)
    (x y : S → ℝ) : (p.map f).cov x y = p.cov (fun r => x (f r)) fun r => y (f r) := by
  simp only [cov, expect_map]

/-- A value of `f` is possible exactly when some possible draw gives it. -/
theorem map_prob_pos_iff {S : Type*} [Fintype S] [DecidableEq S] (p : FreqDist R) (f : R → S)
    (s : S) : 0 < (p.map f).prob s ↔ ∃ r, f r = s ∧ 0 < p.prob r := by
  rw [map_prob]
  constructor
  · intro h
    obtain ⟨r, hr, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
    exact ⟨r, (Finset.mem_filter.mp hr).2, (p.nonneg r).lt_of_ne' hpos⟩
  · rintro ⟨r, hr, hpos⟩
    exact Finset.sum_pos' (fun k _ => p.nonneg k)
      ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩, hpos⟩

/-! ### Independent draws -/

section Prod

variable {S : Type*} [Fintype S]

/-- The distribution of two independent draws, one from `p` and one from `q`. -/
def prod (p : FreqDist R) (q : FreqDist S) : FreqDist (R × S) where
  prob rs := p.prob rs.1 * q.prob rs.2
  nonneg rs := mul_nonneg (p.nonneg rs.1) (q.nonneg rs.2)
  total := by
    rw [Fintype.sum_prod_type, ← Fintype.sum_mul_sum, p.total, q.total, mul_one]

/-- The probability of a pair of independent draws is the product of their probabilities. -/
@[simp] theorem prod_prob (p : FreqDist R) (q : FreqDist S) (rs : R × S) :
    (p.prod q).prob rs = p.prob rs.1 * q.prob rs.2 := rfl

/-- Averaging over two independent draws is averaging over one, then over the other. -/
theorem expect_prod (p : FreqDist R) (q : FreqDist S) (x : R × S → ℝ) :
    (p.prod q).expect x = p.expect fun r => q.expect fun s => x (r, s) := by
  simp only [expect, prod_prob, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

/-- The probability of a pair of independent draws, as an average over one draw after the other. -/
theorem expect_ite_mul_ite [DecidableEq R] [DecidableEq S] (p : FreqDist R) (q : FreqDist S)
    (a : R) (b : S) :
    (p.expect fun r => q.expect fun s => (if r = a then 1 else 0) * if s = b then 1 else 0) =
      p.prob a * q.prob b := by
  simp only [expect_const_mul, expect_ite_eq]
  simp only [mul_comm _ (q.prob b), expect_const_mul, expect_ite_eq]

/-- Averages over independent draws can be taken in either order. -/
theorem expect_comm (p : FreqDist R) (q : FreqDist S) (x : R → S → ℝ) :
    (p.expect fun r => q.expect fun s => x r s) = q.expect fun s => p.expect fun r => x r s := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring

/-- The average of a variable of the first draw. -/
theorem expect_prod_fst (p : FreqDist R) (q : FreqDist S) (f : R → ℝ) :
    ((p.prod q).expect fun x => f x.1) = p.expect f := by
  simp [expect_prod]

/-- The average of a variable of the second draw. -/
theorem expect_prod_snd (p : FreqDist R) (q : FreqDist S) (g : S → ℝ) :
    ((p.prod q).expect fun x => g x.2) = q.expect g := by
  simp [expect_prod]

/-- With independent draws, the average of a product is the product of the averages. -/
theorem expect_prod_mul (p : FreqDist R) (q : FreqDist S) (f : R → ℝ) (g : S → ℝ) :
    ((p.prod q).expect fun x => f x.1 * g x.2) = p.expect f * q.expect g := by
  simp only [expect_prod, expect_const_mul]
  simp only [mul_comm _ (q.expect g), expect_const_mul]

/-- The covariance of two sums over two independent draws from distributions `p` and `q` is the
    sum of the covariances in each. -/
theorem cov_prod_add (p : FreqDist R) (q : FreqDist S) (f g : R → ℝ) (f' g' : S → ℝ) :
    (p.prod q).cov (fun x => f x.1 + f' x.2) (fun x => g x.1 + g' x.2) =
      p.cov f g + q.cov f' g' := by
  have h : (fun x : R × S => (f x.1 + f' x.2) * (g x.1 + g' x.2)) = fun x =>
      (f x.1 * g x.1 + f x.1 * g' x.2) + (g x.1 * f' x.2 + f' x.2 * g' x.2) := by
    funext x; ring
  simp only [cov, h, expect_add, expect_prod_mul]
  rw [expect_prod_fst p q fun r => f r * g r, expect_prod_snd p q fun s => f' s * g' s,
    expect_prod_fst p q f, expect_prod_fst p q g, expect_prod_snd p q f', expect_prod_snd p q g']
  ring

/-- **The mean of two independent draws has half the variance.** -/
theorem var_prod_midpoint (p : FreqDist R) (z : R → ℝ) :
    ((p.prod p).var fun x => (z x.1 + z x.2) / 2) = p.var z / 2 := by
  have h : (fun x : R × R => (z x.1 + z x.2) / 2) =
      fun x => (1 / 2 * z x.1) + (1 / 2 * z x.2) := by
    funext x; ring
  rw [h, ← cov_self, cov_prod_add p p (fun r => 1 / 2 * z r) (fun r => 1 / 2 * z r)
    (fun r => 1 / 2 * z r) (fun r => 1 / 2 * z r), cov_self, var_eq, var_eq]
  simp only [mul_pow, expect_const_mul]
  ring

end Prod

section Draws

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Any number of independent draws, one from each distribution `P k`. -/
def pi (P : κ → FreqDist R) : FreqDist (κ → R) where
  prob x := ∏ k, (P k).prob (x k)
  nonneg x := Finset.prod_nonneg fun k _ => (P k).nonneg _
  total := by
    have h := Finset.prod_univ_sum (fun _ : κ => (Finset.univ : Finset R)) fun k r => (P k).prob r
    rw [Fintype.piFinset_univ] at h
    rw [← h]
    exact Finset.prod_eq_one fun k _ => (P k).total

/-- The expectation of a product of functions of independent draws is the product of their
    expectations. -/
theorem expect_pi_prod (P : κ → FreqDist R) (f : κ → R → ℝ) :
    ((pi P).expect fun x => ∏ k, f k (x k)) = ∏ k, (P k).expect (f k) := by
  have h := Finset.prod_univ_sum (fun _ : κ => (Finset.univ : Finset R))
    fun k r => (P k).prob r * f k r
  rw [Fintype.piFinset_univ] at h
  simp only [expect, pi, ← Finset.prod_mul_distrib]
  exact h.symm

/-- Averaging a function of two different draws, one factor for each. -/
theorem expect_pi_mul (P : κ → FreqDist R) {j k : κ} (hjk : j ≠ k) (f g : R → ℝ) :
    ((pi P).expect fun x => f (x j) * g (x k)) = (P j).expect f * (P k).expect g := by
  have h := expect_pi_prod P fun i r => (if i = j then f r else 1) * if i = k then g r else 1
  have hl : ∀ x : κ → R, ∏ i, ((if i = j then f (x i) else 1) * if i = k then g (x i) else 1) =
      f (x j) * g (x k) := fun x => by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ j fun i => f (x i),
      Finset.prod_ite_eq' Finset.univ k fun i => g (x i)]
    simp
  have hr : ∀ i, ((P i).expect fun r => (if i = j then f r else 1) * if i = k then g r else 1) =
      (if i = j then (P i).expect f else 1) * if i = k then (P i).expect g else 1 := fun i => by
    by_cases hj : i = j
    · simp [hj, hjk]
    · simp only [ite_eq_right hj, one_mul]
      by_cases hk : i = k <;> simp [hk]
  simp only [hl, hr] at h
  rw [h, Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ j fun i => (P i).expect f,
    Finset.prod_ite_eq' Finset.univ k fun i => (P i).expect g]
  simp

/-- Averaging a function of one of the draws is averaging over its distribution. -/
theorem expect_pi_apply (P : κ → FreqDist R) (k : κ) (f : R → ℝ) :
    ((pi P).expect fun x => f (x k)) = (P k).expect f := by
  have h := expect_pi_prod P fun i r => if i = k then f r else 1
  have hr : ∀ i, ((P i).expect fun r => if i = k then f r else 1) =
      if i = k then (P i).expect f else 1 := fun i => by
    by_cases hk : i = k <;> simp [hk]
  simp only [hr] at h
  rw [Finset.prod_ite_eq' Finset.univ k fun i => (P i).expect f] at h
  simpa [Finset.prod_ite_eq'] using h

end Draws

/-! ### A draw from one of several distributions -/

section Pool

variable {κ : Type*} [Fintype κ]

/-- Weighted pooling of a family of distributions `P k` with weights `w`: a group `k` is drawn
    from `w`, then a category from `P k`. -/
def pool (w : FreqDist κ) (P : κ → FreqDist R) : FreqDist R where
  prob r := w.expect fun k => (P k).prob r
  nonneg r := w.expect_nonneg fun k => (P k).nonneg r
  total := by
    rw [← w.expect_finsetSum]
    simp only [FreqDist.total]
    exact w.expect_const 1

/-- Averaging over a pooled distribution is averaging the averages within its groups. -/
theorem expect_pool (w : FreqDist κ) (P : κ → FreqDist R) (x : R → ℝ) :
    (w.pool P).expect x = w.expect fun k => (P k).expect x := by
  simp only [expect, pool, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => by ring

/-- Weighted law of total variance for a pooled distribution. -/
theorem var_pool (w : FreqDist κ) (P : κ → FreqDist R) (x : R → ℝ) :
    (w.pool P).var x = w.expect (fun k => (P k).var x) + w.var (fun k => (P k).expect x) := by
  simp only [var_eq, expect_pool, expect_sub]
  ring

/-- Weighted mean concentration equals the concentration of the pooled distribution plus the
    sum of category-wise variances. -/
theorem expect_concentration_pool (w : FreqDist κ) (P : κ → FreqDist R) :
    w.expect (fun k => _root_.concentration (P k).prob) =
      _root_.concentration (w.pool P).prob + ∑ r, w.var (fun k => (P k).prob r) := by
  unfold _root_.concentration
  rw [w.expect_finsetSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [w.var_eq]
  simp only [pool]
  ring

/-- The mixture of two distributions: a draw from `q` with probability `t`, and from `p`
    otherwise. -/
noncomputable def mix (t : unitInterval) (p q : FreqDist R) : FreqDist R where
  prob r := (1 - t) * p.prob r + t * q.prob r
  nonneg r := add_nonneg (mul_nonneg (sub_nonneg.mpr (unitInterval.le_one t)) (p.nonneg r))
    (mul_nonneg (unitInterval.nonneg t) (q.nonneg r))
  total := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, p.total, q.total]
    ring

/-- The probability of a category in a mixture. -/
@[simp] theorem mix_prob (t : unitInterval) (p q : FreqDist R) (r : R) :
    (mix t p q).prob r = (1 - t) * p.prob r + t * q.prob r := rfl

/-- Averaging over a mixture is averaging the averages over its two parts. -/
theorem expect_mix (t : unitInterval) (p q : FreqDist R) (x : R → ℝ) :
    (mix t p q).expect x = (1 - t) * p.expect x + t * q.expect x := by
  simp only [expect, mix_prob, add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]

/-- The equal mixture of two distributions: a draw from either, with probability `1/2` each. -/
noncomputable def midpoint (p q : FreqDist R) : FreqDist R where
  prob r := (p.prob r + q.prob r) / 2
  nonneg r := div_nonneg (add_nonneg (p.nonneg r) (q.nonneg r)) zero_le_two
  total := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, p.total, q.total]
    norm_num

/-- The probability of a category in an equal mixture. -/
@[simp] theorem midpoint_prob (p q : FreqDist R) (r : R) :
    (midpoint p q).prob r = (p.prob r + q.prob r) / 2 := rfl

/-- The two distributions of an equal mixture play the same role. -/
theorem midpoint_comm (p q : FreqDist R) : midpoint p q = midpoint q p := by
  ext r
  simp only [midpoint_prob, add_comm]

/-- The equal mixture of a distribution with itself is that distribution. -/
@[simp] theorem midpoint_self (p : FreqDist R) : midpoint p p = p := by
  ext r
  simp

/-- Averaging over an equal mixture is the mean of the averages over its two parts. -/
theorem expect_midpoint (p q : FreqDist R) (x : R → ℝ) :
    (midpoint p q).expect x = (p.expect x + q.expect x) / 2 := by
  simp only [expect, midpoint_prob, div_mul_eq_mul_div, add_mul, ← Finset.sum_div,
    Finset.sum_add_distrib]

end Pool

/-! ### Weights and populations -/

/-- The distribution proportional to nonnegative weights that are not all zero. -/
noncomputable def normalize (W : R → ℝ) (h0 : ∀ r, 0 ≤ W r) (h : ∑ r, W r ≠ 0) : FreqDist R where
  prob r := W r / ∑ k, W k
  nonneg r := div_nonneg (h0 r) (Finset.sum_nonneg fun k _ => h0 k)
  total := by rw [← Finset.sum_div, div_self h]

/-- A normalized weight is the weight over the total. -/
@[simp] theorem normalize_prob (W : R → ℝ) (h0 : ∀ r, 0 ≤ W r) (h : ∑ r, W r ≠ 0) (r : R) :
    (normalize W h0 h).prob r = W r / ∑ k, W k := rfl

/-- Averaging over normalized weights is the weighted sum over the total weight. -/
theorem expect_normalize (W : R → ℝ) (h0 : ∀ r, 0 ≤ W r) (h : ∑ r, W r ≠ 0) (x : R → ℝ) :
    (normalize W h0 h).expect x = (∑ r, W r * x r) / ∑ r, W r := by
  simp only [expect, normalize_prob, div_mul_eq_mul_div, ← Finset.sum_div]

/-- The uniform distribution on a nonempty finite type. -/
noncomputable def uniform (ι : Type*) [Fintype ι] [Nonempty ι] : FreqDist ι where
  prob _ := 1 / Fintype.card ι
  nonneg _ := by positivity
  total := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

section Uniform

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Under the uniform distribution, the expectation is the population mean `𝔼`. -/
theorem expect_uniform (f : ι → ℝ) : (uniform ι).expect f = 𝔼[f] := by
  simp only [expect, uniform, 𝔼_eq_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Under the uniform distribution, the variance is the population variance `Var`. -/
theorem var_uniform (f : ι → ℝ) : (uniform ι).var f = Var[f] := by
  rw [var_eq, expect_uniform, expect_uniform, Var_eq_𝔼_sq_sub]

/-- Under the uniform distribution, the covariance is the population covariance `Cov`. -/
theorem cov_uniform (f g : ι → ℝ) : (uniform ι).cov f g = Cov[f, g] := by
  rw [cov, expect_uniform, expect_uniform, expect_uniform, Cov_eq_sub]

end Uniform

end FreqDist
