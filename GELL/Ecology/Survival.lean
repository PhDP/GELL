module

public import GELL.Time
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# Survival

The probability `l(x)` that an individual is alive at age `x` (Roff 1992, 2002): `1` at birth,
never increasing, and between `0` and `1`. A constant hazard `μ` gives exponential survival,
`l(x) = e^{-μx}` (`Survival.constantHazard`); a mortality pulse kills a fraction of the individuals
reaching an age (`Survival.pulse`).

## References

* Roff, D. A. (1992). *The Evolution of Life Histories: Theory and Analysis*. Chapman & Hall.
* Roff, D. A. (2002). *Life History Evolution*. Sinauer.
-/

/-- Survival: the probability `l(x)` that an individual is alive at age `x`. -/
structure Survival where
  /-- The probability of being alive at each age. -/
  prob : Age → ℝ
  /-- Every individual is alive at birth. -/
  prob_zero : prob 0 = 1
  /-- Survival never increases with age. -/
  antitone : Antitone prob
  nonneg : ∀ x, 0 ≤ prob x
  le_one : ∀ x, prob x ≤ 1

namespace Survival

instance : CoeFun Survival fun _ => Age → ℝ := ⟨prob⟩

variable (l : Survival)

/-- Before birth, survival is `1`. -/
theorem eq_one_of_nonpos {x : Age} (hx : x ≤ 0) : l x = 1 :=
  le_antisymm (l.le_one x) (l.prob_zero ▸ l.antitone hx)

/-- Survival with a constant hazard `μ`: exponential, `l(x) = e^{-μx}`. -/
noncomputable def constantHazard (μ : ℝ) (hμ : 0 ≤ μ) : Survival where
  prob x := Real.exp (-(μ * max x 0))
  prob_zero := by simp
  antitone x y hxy :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (max_le_max hxy le_rfl) hμ))
  nonneg _ := (Real.exp_pos _).le
  le_one _ := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hμ (le_max_right _ _)))

/-- Survival with a mortality pulse at age `a`: a fraction `1 - c` of the individuals reaching age
    `a` die there, after reproducing at that age. -/
noncomputable def pulse (a c : Age) (ha : 0 ≤ a) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) : Survival where
  prob x := if x ≤ a then l x else c * l x
  prob_zero := by simp [ha, l.prob_zero]
  antitone x y hxy := by
    dsimp only
    split_ifs with hy hx hx
    · exact l.antitone hxy
    · exact absurd (hxy.trans hy) hx
    · exact (mul_le_of_le_one_left (l.nonneg y) hc₁).trans (l.antitone hxy)
    · exact mul_le_mul_of_nonneg_left (l.antitone hxy) hc₀
  nonneg x := by
    split_ifs
    · exact l.nonneg x
    · exact mul_nonneg hc₀ (l.nonneg x)
  le_one x := by
    split_ifs
    · exact l.le_one x
    · exact (mul_le_of_le_one_left (l.nonneg x) hc₁).trans (l.le_one x)

end Survival
