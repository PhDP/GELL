module

public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Trait values

The value one individual carries for one trait. A threshold trait stores whether it is
expressed: its continuous liability is latent, a quantity of the model rather than data
(Wright 1934; Falconer 1965).

## References

* Falconer, D. S. (1965). The inheritance of liability to certain diseases, estimated from the
  incidence among relatives. *Ann. Hum. Genet.* 29, 51–76.
* Wright, S. (1934). An analysis of variability in number of digits in an inbred strain of
  guinea pigs. *Genetics* 19, 506–536.
-/

/-- The value an individual carries for a single trait.

* `categorical`: discrete factor level (e.g. allele, colour morph).
* `threshold`: whether the trait is expressed (e.g. affected by a disease), which happens once a
  latent continuous liability reaches a threshold `θ` (Falconer 1965).
* `continuous`: quantitative trait (e.g. height, mass, fitness).
* `meristic`: discrete count (e.g. bristles, offspring). -/
inductive TraitValue where
  /-- A level among several, without an order. -/
  | categorical (level : String)
  /-- Whether the trait is expressed. -/
  | threshold (affected : Bool)
  /-- A measurement. -/
  | continuous (value : ℝ)
  /-- A count. -/
  | meristic (count : ℕ)

namespace TraitValue

/-! ### Readers

Each reader extracts a value only for its matching constructor and returns `none` otherwise.
There is no total `TraitValue → ℝ`, so categories cannot enter numerical formulas without an
explicit coding. -/

/-- The value of a continuous trait. -/
def continuous? : TraitValue → Option ℝ
  | .continuous v => some v
  | _ => none

/-- The count of a meristic trait. -/
def meristic? : TraitValue → Option ℕ
  | .meristic n => some n
  | _ => none

/-- Whether a threshold trait is expressed. -/
def affected? : TraitValue → Option Bool
  | .threshold b => some b
  | _ => none

/-- The level of a categorical trait. -/
def categorical? : TraitValue → Option String
  | .categorical l => some l
  | _ => none

/-- A continuous trait is read as its value. -/
@[simp] theorem continuous?_continuous (v : ℝ) : (continuous v).continuous? = some v := rfl

/-- A meristic trait is read as its count. -/
@[simp] theorem meristic?_meristic (n : ℕ) : (meristic n).meristic? = some n := rfl

/-- A threshold trait is read as whether it is expressed. -/
@[simp] theorem affected?_threshold (b : Bool) : (threshold b).affected? = some b := rfl

/-- A categorical trait is read as its level. -/
@[simp] theorem categorical?_categorical (l : String) : (categorical l).categorical? = some l := rfl

/-- Only a continuous trait is read as continuous. -/
theorem eq_continuous_of_continuous? {t : TraitValue} {v : ℝ} (h : t.continuous? = some v) :
    t = .continuous v := by
  cases t <;> simp_all [continuous?]

/-- Only a categorical trait is read as categorical. -/
theorem eq_categorical_of_categorical? {t : TraitValue} {l : String} (h : t.categorical? = some l) :
    t = .categorical l := by
  cases t <;> simp_all [categorical?]

/-! ### Codings -/

/-- Indicator coding for a categorical level: `1` at `level`, `0` elsewhere. -/
def dummy (level l : String) : ℝ := if l = level then 1 else 0

/-- An indicator is never negative. -/
theorem dummy_nonneg (level l : String) : 0 ≤ dummy level l := by
  unfold dummy; split <;> norm_num

/-- An indicator is at most `1`. -/
theorem dummy_le_one (level l : String) : dummy level l ≤ 1 := by
  unfold dummy; split <;> norm_num

/-- The indicator is `1` at the coded level. -/
@[simp] theorem dummy_self (level : String) : dummy level level = 1 := by
  simp [dummy]

/-- The indicator is `0` at every other level. -/
theorem dummy_ne {level l : String} (h : l ≠ level) : dummy level l = 0 := by
  simp [dummy, h]

/-- An indicator is its own square. -/
theorem dummy_sq (level l : String) : dummy level l ^ 2 = dummy level l := by
  unfold dummy; split <;> norm_num

/-- The liability model of a threshold trait: expressed (`1`) once the latent liability `l`
    reaches `θ`, not expressed (`0`) below it. -/
noncomputable def expressedAt (θ l : ℝ) : ℝ := if θ ≤ l then 1 else 0

/-- Expression is never negative. -/
theorem expressedAt_nonneg (θ l : ℝ) : 0 ≤ expressedAt θ l := by
  unfold expressedAt; split <;> norm_num

/-- Expression is at most `1`. -/
theorem expressedAt_le_one (θ l : ℝ) : expressedAt θ l ≤ 1 := by
  unfold expressedAt; split <;> norm_num

/-- A liability that reaches the threshold is expressed. -/
theorem expressedAt_eq_one_of_le {θ l : ℝ} (h : θ ≤ l) : expressedAt θ l = 1 :=
  ite_eq_left h

/-- A liability below the threshold is not expressed. -/
theorem expressedAt_eq_zero_of_lt {θ l : ℝ} (h : l < θ) : expressedAt θ l = 0 :=
  ite_eq_right (not_le.mpr h)

/-- Expression never decreases with liability. -/
theorem expressedAt_mono (θ : ℝ) : Monotone (expressedAt θ) := by
  intro x y hxy
  unfold expressedAt
  split_ifs with hx hy
  · exact le_rfl
  · exact absurd (hx.trans hxy) hy
  · norm_num
  · exact le_rfl

end TraitValue
