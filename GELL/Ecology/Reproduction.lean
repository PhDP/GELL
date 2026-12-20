module

public import GELL.Time
public import GELL.Genetics.GeneticSystem
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

/-!
# Reproduction

The reproduction of an individual, in three parts.
* *When*: for each mode (`Mode`), the expected number of reproductive events by age, for an
  individual alive at that age. It is a measure, so that it can be a rate, for repeated breeding
  (`Reproduction.continual`), or a point mass, for a single breeding event
  (`Reproduction.semelparous`).
* *How many*: the number of offspring of an event, a natural number with a distribution that can
  depend on the mode and the age (clutches, litters).
* *What share*: the share of the individual's genes that an offspring of each mode carries, which
  depends on its genome (`GELL.Genetics.GeneticSystem`): `1/2` per outcrossed offspring for a
  diploid, `1` for a haploid father.

No reproduction happens before or at birth (`Reproduction.events_Iic_zero`).
-/

open MeasureTheory Set
open scoped ENNReal NNReal

/-- The mean of a distribution of numbers of offspring. -/
noncomputable def clutchMean (κ : PMF ℕ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * (κ n).toReal

theorem clutchMean_nonneg (κ : PMF ℕ) : 0 ≤ clutchMean κ :=
  tsum_nonneg fun n => mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg

/-- Reproduction: when an individual reproduces and by which mode, how many offspring each event
    produces, and the share of its genes each offspring carries. -/
structure Reproduction where
  /-- The expected number of reproductive events of each mode by age, for an individual alive at
      that age: a rate for repeated breeding, a point mass for a single breeding event. -/
  events : Mode → Measure Age
  /-- The distribution of the number of offspring of an event of mode `m` at age `x`. -/
  clutch : Mode → Age → PMF ℕ
  /-- The share of the individual's genes that an offspring of each mode carries. -/
  share : Mode → ℝ
  /-- No reproduction before or at birth. -/
  events_Iic_zero : ∀ m, events m (Iic 0) = 0
  /-- Clutches have a finite mean. -/
  clutch_summable : ∀ m x, Summable fun n : ℕ => (n : ℝ) * (clutch m x n).toReal
  share_nonneg : ∀ m, 0 ≤ share m
  share_le_one : ∀ m, share m ≤ 1

namespace Reproduction

variable (R : Reproduction)

/-- The mean number of offspring of an event of mode `m` at age `x`. -/
noncomputable def meanClutch (m : Mode) (x : Age) : ℝ :=
  clutchMean (R.clutch m x)

theorem meanClutch_nonneg (m : Mode) (x : Age) : 0 ≤ R.meanClutch m x :=
  clutchMean_nonneg _

/-- Reproduction by mode `m` only: obligately asexual for `clonal`, obligately outcrossing for
    `outcrossed`. -/
def UsesOnly (m : Mode) : Prop :=
  ∀ m', m' ≠ m → R.events m' = 0

/-- Continual reproduction: events of each mode `m` at a constant rate `β m` at every age after
    birth, with clutches whose mean `k m` does not depend on age, so that the genetic
    contribution per unit of time is `c = ∑ₘ share m · β m · k m`. -/
def IsContinual (c : ℝ) : Prop :=
  ∃ (β : Mode → ℝ≥0) (k : Mode → ℝ),
    (∀ m, R.events m = (β m : ℝ≥0∞) • volume.restrict (Ioi 0)) ∧ (∀ m x, R.meanClutch m x = k m) ∧
      ∑ m, R.share m * (β m * k m) = c

/-- No reproduction at all, as in sterile workers. -/
noncomputable def sterile : Reproduction where
  events _ := 0
  clutch _ _ := PMF.pure 0
  share := Mode.diploidShare
  events_Iic_zero _ := by simp
  clutch_summable _ _ := summable_of_ne_finset_zero (s := ∅) fun n _ => by
    rcases n with _ | n <;> simp [PMF.pure_apply]
  share_nonneg := Mode.diploidShare_nonneg
  share_le_one := Mode.diploidShare_le_one

/-- Semelparity: a single reproductive event, of mode `m`, at age `a`, with clutch `κ`. -/
noncomputable def semelparous (m : Mode) (a : Age) (ha : 0 < a) (κ : PMF ℕ)
    (hκ : Summable fun n : ℕ => (n : ℝ) * (κ n).toReal) (share : Mode → ℝ)
    (h₀ : ∀ m, 0 ≤ share m) (h₁ : ∀ m, share m ≤ 1) : Reproduction where
  events m' := if m' = m then Measure.dirac a else 0
  clutch _ _ := κ
  share := share
  events_Iic_zero m' := by
    split_ifs
    · rw [Measure.dirac_apply' a measurableSet_Iic]
      simp [not_le.mpr ha]
    · rfl
  clutch_summable _ _ := hκ
  share_nonneg := h₀
  share_le_one := h₁

/-- Continual reproduction of mode `m`, at rate `β` at every age after birth, with clutch `κ`. -/
noncomputable def continual (m : Mode) (β : ℝ≥0) (κ : PMF ℕ)
    (hκ : Summable fun n : ℕ => (n : ℝ) * (κ n).toReal) (share : Mode → ℝ)
    (h₀ : ∀ m, 0 ≤ share m) (h₁ : ∀ m, share m ≤ 1) : Reproduction where
  events m' := if m' = m then (β : ℝ≥0∞) • volume.restrict (Ioi 0) else 0
  clutch _ _ := κ
  share := share
  events_Iic_zero m' := by
    split_ifs
    · rw [smul_apply, Measure.restrict_apply measurableSet_Iic,
        show Iic (0 : ℝ) ∩ Ioi 0 = ∅ from Set.eq_empty_of_forall_notMem fun x hx =>
          not_lt.mpr hx.1 hx.2]
      simp
    · rfl
  clutch_summable _ _ := hκ
  share_nonneg := h₀
  share_le_one := h₁

/-- Continual reproduction of mode `m` at rate `β` contributes `share m · β · mean clutch` per unit
    of time. -/
theorem isContinual_continual (m : Mode) (β : ℝ≥0) (κ : PMF ℕ)
    (hκ : Summable fun n : ℕ => (n : ℝ) * (κ n).toReal) (share : Mode → ℝ)
    (h₀ : ∀ m, 0 ≤ share m) (h₁ : ∀ m, share m ≤ 1) :
    (continual m β κ hκ share h₀ h₁).IsContinual (share m * (β * clutchMean κ)) := by
  classical
  refine ⟨fun m' => if m' = m then β else 0, fun _ => clutchMean κ, fun m' => ?_,
    fun _ _ => rfl, ?_⟩
  · by_cases hm : m' = m <;> simp [continual, hm]
  · rw [Finset.sum_eq_single m (fun m' _ hm' => by simp [hm'])
      (fun h => absurd (Finset.mem_univ m) h)]
    simp [continual]

end Reproduction
