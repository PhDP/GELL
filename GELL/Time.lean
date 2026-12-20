module

public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Time

Time is continuous, so that species with very different time scales can live together, each
individual at its own age. `Time` is calendar time and `Age` the time since an individual's birth;
both are real numbers.

Ages before birth are negative. An individual is then not alive (`Individual.aliveProb`), its
survival is `1` (`Survival.eq_one_of_nonpos`), and it does not reproduce
(`Reproduction.events_Iic_zero`). With nonnegative reals instead, the age `t - birth` of an
individual not yet born would be cut to `0`, so that it would look like a newborn.
-/

/-- Calendar time. -/
abbrev Time := ℝ

/-- The age of an individual: the time since its birth. -/
abbrev Age := ℝ
