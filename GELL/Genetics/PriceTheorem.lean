module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import GELL.Mathematics.PopStatistics
public import GELL.Mathematics.Frequencies
public import GELL.Genetics.SelectionDifferential

@[expose] public section

/-!
# The Price theorem

Discrete-time and continuous-time derivations of the Price equation (Price 1970, 1972), following
Rice (2004, ch. 6). The continuous-time equation is derived for lineages of any nonnegative
abundances (`continuousPriceTheorem_weighted_derivation`); equal abundances are the uniform case
(`continuousPriceTheorem_derivation`).

## References

* Page, K. M. & Nowak, M. A. (2002). Unifying evolutionary dynamics. *J. Theor. Biol.* 219,
  93–98.
* Price, G. R. (1970). Selection and covariance. *Nature* 227, 520–521.
* Price, G. R. (1972). Extension of covariance selection mathematics. *Ann. Hum. Genet.* 35,
  485–490.
* Rice, S. H. (2004). *Evolutionary Theory: Mathematical and Conceptual Foundations*. Sinauer.
-/

variable {ι : Type*} [Fintype ι]

/-- Transmission bias `δ` is zero. -/
def NoTransmissionBias (δ : ι → ℝ) : Prop :=
  δ = 0

/-- Discrete-time Price theorem: `(1 / E[w]) * (Cov[w, φ] + E[wδ])` (Price 1970).
    Algebraically valid for any `w : ι → ℝ` (evaluating to `0` if `E[w] = 0` under Lean's
    `1 / 0 = 0` convention); biologically, Wrightian fitness satisfies `0 ≤ w i` and `0 < E[w]`. -/
noncomputable def priceTheorem (w φ δ : ι → ℝ) : ℝ :=
  (1 / 𝔼[w]) * (Cov[w, φ] + 𝔼[fun i => w i * δ i])

/-- Without transmission bias, the Price theorem reduces to the phenotypic selection differential
    `Cov[w, φ] / E[w]`. -/
theorem priceTheorem_of_noTransmissionBias (w φ : ι → ℝ) {δ : ι → ℝ}
    (h : NoTransmissionBias δ) : priceTheorem w φ δ = selectionDifferential w φ := by
  rw [show δ = 0 from h]
  simp only [priceTheorem, selectionDifferential, Pi.zero_apply, mul_zero, 𝔼_const_zero, add_zero]

/-- First-principles derivation of the discrete-time Price theorem over any finite population `ι`
    (Rice 2004, ch. 6). Parent `i` leaves `W i` descendants (with at least one `W i ≠ 0`, hence
    `Nonempty ι`), and descendant `j` of parent `i` has trait `φ i + δ i j`. -/
theorem priceTheorem_derivation
    (W : ι → ℕ) -- Function for the number of descendants.
    (hW : ∃ i, W i ≠ 0) -- There exists (∃) an individual i with W i ≠ 0.
    (φ : ι → ℝ) -- Individuals map to a real-valued trait φ.
    (δ : (i : ι) → Fin (W i) → ℝ) -- δ over all descendants of i.
    : -- The thing to prove (`Fintype.card ι` is the population size N):
    (1 / ((Fintype.card ι : ℝ) * 𝔼[fun i => (W i : ℝ)])) *
        (∑ i, ∑ j : Fin (W i), (φ i + δ i j)) - 𝔼[φ]
    = priceTheorem (fun i => (W i : ℝ)) φ (fun i => 𝔼[δ i]) := by
  obtain ⟨i0, hi0⟩ := hW -- i0 is a parent with descendants (hi0 : W i0 ≠ 0).
  have : Nonempty ι := ⟨i0⟩ -- So the population isn't empty...
  have hNe : (Fintype.card ι : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero -- ...and N ≠ 0.
  have hWsum_pos : (0 : ℝ) < ∑ i, (W i : ℝ) :=
    Finset.sum_pos' (fun i _ => Nat.cast_nonneg (W i))
      ⟨i0, Finset.mem_univ _, Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi0)⟩
  -- `hWbar_ne` says: The expectation of fitness for all individuals isn't 0.
  have hWbar_ne : 𝔼[fun i => (W i : ℝ)] ≠ 0 := by
    rw [𝔼_eq_sum]
    exact (div_pos hWsum_pos (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  -- `hsplit` says: for a given `i`, summing over descendants gives
  -- (W i) * φ i + (W i) * E[δ i].
  have hsplit : ∀ i, ∑ j : Fin (W i), (φ i + δ i j) =
      (W i : ℝ) * φ i + (W i : ℝ) * 𝔼[δ i] := by
    intro i
    rcases eq_or_ne (W i) 0 with hi0' | hine
    · simp [hi0']
    · have hipos : (0 : ℝ) < (W i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hine)
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_fin]
      congr 1
      rw [𝔼_eq_sum, Fintype.card_fin, mul_div_cancel₀ _ hipos.ne']
  -- `hNsum` is just saying 'total = count * mean' since it's used twice after:
  have hNsum : ∀ f : ι → ℝ, ∑ i, f i = (Fintype.card ι : ℝ) * 𝔼[f] := fun f => by
    rw [𝔼_eq_sum, mul_div_cancel₀ _ hNe]
  simp_rw [hsplit, Finset.sum_add_distrib, hNsum]
  unfold priceTheorem
  rw [Cov_eq_sub]
  field_simp [hNe, hWbar_ne]
  ring

/-- `hW` cannot be dropped: without it the identity is false. With one parent, no
    descendants and trait `1`, the left side is `-1` and the right side is `0`. -/
theorem priceTheorem_derivation_needs_hW :
    ¬ ∀ (ι : Type) [Fintype ι]
      (W : ι → ℕ) (φ : ι → ℝ) (δ : (i : ι) → Fin (W i) → ℝ),
      (1 / ((Fintype.card ι : ℝ) * 𝔼[fun i => (W i : ℝ)])) *
          (∑ i, ∑ j : Fin (W i), (φ i + δ i j)) - 𝔼[φ] =
        priceTheorem (fun i => (W i : ℝ)) φ (fun i => 𝔼[δ i]) := by
  intro h
  have := h (Fin 1) (fun _ => 0) (fun _ => 1) (fun _ j => Fin.elim0 j)
  simp [priceTheorem, 𝔼_const] at this

/-! ## Continuous-time Price equation -/

/-- Continuous-time Price equation for per-capita growth rates `r` and within-lineage trait rates
    `φ_dot`: `dφ̄/dt = Cov[r, φ] + E[φ_dot]`. -/
noncomputable def continuousPriceTheorem (r φ φ_dot : ι → ℝ) : ℝ :=
  Cov[r, φ] + 𝔼[φ_dot]

/-- Abundance-weighted continuous-time Price equation under lineage frequency distribution `q`:
    `dφ̄/dt = Cov_q[r, φ] + E_q[φ_dot]` (Page & Nowak 2002; Rice 2004). -/
def continuousPriceTheoremWeighted {κ : Type*} [Fintype κ] (q : FreqDist κ)
    (r φ φ_dot : κ → ℝ) : ℝ :=
  q.cov r φ + q.expect φ_dot

/-- Under uniform weights, the weighted continuous-time Price equation reduces to
    `continuousPriceTheorem`. -/
theorem continuousPriceTheoremWeighted_uniform [Nonempty ι] (r φ φ_dot : ι → ℝ) :
    continuousPriceTheoremWeighted (FreqDist.uniform ι) r φ φ_dot =
      continuousPriceTheorem r φ φ_dot := by
  rw [continuousPriceTheoremWeighted, continuousPriceTheorem, FreqDist.cov_uniform,
    FreqDist.expect_uniform]

/-- General derivation of the continuous-time Price equation for arbitrary non-negative initial
    lineage abundances `n i 0` with positive total abundance `0 < ∑ i, n i 0`. -/
theorem continuousPriceTheorem_weighted_derivation {κ : Type*} [Fintype κ]
    (n z : κ → ℝ → ℝ) (r z_dot : κ → ℝ)
    (hn0_nonneg : ∀ i, 0 ≤ n i 0) (hN0_pos : 0 < ∑ i, n i 0)
    (hn : ∀ i, HasDerivAt (n i) (r i * n i 0) 0)
    (hz : ∀ i, HasDerivAt (z i) (z_dot i) 0) :
    HasDerivAt (fun t => (∑ i, n i t * z i t) / ∑ i, n i t)
      (continuousPriceTheoremWeighted
        (FreqDist.normalize (fun i => n i 0) hn0_nonneg hN0_pos.ne') r (fun i => z i 0) z_dot)
      0 := by
  have hden : HasDerivAt (fun t => ∑ i, n i t) (∑ i, r i * n i 0) 0 := by
    have hfn : (fun t => ∑ i, n i t) = ∑ i, n i := by funext t; simp
    rw [hfn]
    exact HasDerivAt.sum (u := Finset.univ) fun i _ => hn i
  have hnum : HasDerivAt (fun t => ∑ i, n i t * z i t)
      (∑ i, (r i * n i 0 * z i 0 + n i 0 * z_dot i)) 0 := by
    have hprod : ∀ i ∈ (Finset.univ : Finset κ),
        HasDerivAt (fun t => n i t * z i t) (r i * n i 0 * z i 0 + n i 0 * z_dot i) 0 := by
      intro i _
      exact (hn i).mul (hz i)
    have hfn : (fun t => ∑ i, n i t * z i t) = ∑ i, fun t => n i t * z i t := by funext t; simp
    rw [hfn]
    exact HasDerivAt.sum hprod
  convert hnum.div hden hN0_pos.ne' using 1
  simp only [continuousPriceTheoremWeighted, FreqDist.cov, FreqDist.expect,
    FreqDist.normalize_prob]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  have h1 : (∑ i, (r i * n i 0 * z i 0 + n i 0 * z_dot i)) =
      (∑ i, n i 0 * (r i * z i 0)) + ∑ i, n i 0 * z_dot i := by
    rw [Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : (∑ i, r i * n i 0) = ∑ i, n i 0 * r i :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2]
  field_simp [hN0_pos.ne']
  ring

/-- Derivative of the population mean trait at `t = 0` when each lineage starts at equal
    abundance `n i 0 = c ≠ 0` with growth rate `r i` and trait velocity `z_dot i`: the uniform
    case of `continuousPriceTheorem_weighted_derivation`, since the mean trait does not change
    when every abundance is divided by `c` (valid algebraically for any `c ≠ 0`; biologically
    `0 < c`). -/
theorem continuousPriceTheorem_derivation [Nonempty ι] {c : ℝ} (hc : c ≠ 0)
    (n z : ι → ℝ → ℝ) (r z_dot : ι → ℝ)
    (hn0 : ∀ i, n i 0 = c)
    (hn : ∀ i, HasDerivAt (n i) (r i * c) 0)
    (hz : ∀ i, HasDerivAt (z i) (z_dot i) 0) :
    HasDerivAt (fun t => (∑ i, n i t * z i t) / ∑ i, n i t)
      (continuousPriceTheorem r (fun i => z i 0) z_dot) 0 := by
  -- Abundances relative to their common initial value.
  have hm0 : ∀ i, (fun t => n i t / c) 0 = 1 := fun i => by
    simp only [hn0 i, div_self hc]
  have hmpos : (0 : ℝ) < ∑ i : ι, (fun t => n i t / c) 0 := by
    simp only [hm0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hm : ∀ i, HasDerivAt (fun t => n i t / c) (r i * (fun t => n i t / c) 0) 0 := fun i => by
    rw [hm0 i, mul_one]
    have h := (hn i).div_const c
    rwa [mul_div_assoc, div_self hc, mul_one] at h
  have hm0' : ∀ i, 0 ≤ (fun t => n i t / c) 0 := fun i => (hm0 i).symm ▸ zero_le_one
  have key := continuousPriceTheorem_weighted_derivation (fun i t => n i t / c) z r z_dot
    hm0' hmpos hm hz
  have hq : FreqDist.normalize (fun i : ι => (fun t => n i t / c) 0) hm0' hmpos.ne' =
      FreqDist.uniform ι := by
    ext i
    simp only [FreqDist.normalize_prob, hm0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, FreqDist.uniform]
  rw [hq, continuousPriceTheoremWeighted_uniform] at key
  have hfun : (fun t => (∑ i, n i t * z i t) / ∑ i, n i t) =
      fun t => (∑ i, n i t / c * z i t) / ∑ i, n i t / c := by
    funext t
    have h1 : ∑ i, n i t / c * z i t = (∑ i, n i t * z i t) / c := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [← Finset.sum_div, h1, div_div_div_cancel_right₀ hc]
  rw [hfun]
  exact key
