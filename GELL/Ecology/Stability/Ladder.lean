module

public import GELL.Mathematics.Delay
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Probability.Moments.Variance

@[expose] public section

/-!
# The stability ladder: structures of sensitivities

The sensitivity `a i j` of individual `i` to individual `j` is how much `i`'s developed state
responds to `j`'s (`Trajectory.HasSensitivityOn`). Perturbations fade at rate `r` when the
sensitivities contract nonnegative weights at rate `r` (`Trajectory.dist_le_of_hasSensitivityOn`),
and never fade when they have an eigenvector with an eigenvalue of magnitude `1` or more
(`Trajectory.le_dist_linearResponse_of_one_le_abs`). Each rung of the ladder is a structure of
sensitivities and its rate, among the `N` individuals `J` that count, such as those alive. This
module holds the algebra; `GELL.Ecology.Stability.Native` and `GELL.Ecology.Stability.Pools` show
which development produces each structure.

* *Identical individuals* (`identicalSensitivity`): rate `a (N - 1)`.
* *Budgets*: a sensitivity `b / (N - 1)` gives the rate `b` (`identicalSensitivity_budget`).
* *Variation in sensitivity and effect* (`sensitivityEffect`): rate `r` when
  `∑ j, s j e j / (r + s j e j) ≤ 1` (`sensitivityEffect_contracts`), a sharp threshold
  (`sensitivityEffect_eigen`); for a given mean of `s e`, identical individuals are the least
  stable (`sensitivityEffect_contracts_of_mean`).
* *Environmental variance*: sensitivities read from the driver drawn never destabilize when
  plasticity is concave, as when it is linear (`concavePlasticity_contracts_of_concaveOn`,
  `linearPlasticity_contracts`), and can when it is convex
  (`Ecosystem.exists_not_converging_of_convexPlasticity`). Shared variance is not averaged out by
  more individuals (`variance_sum_drivers`).
* *Compartments* (`compartmentSensitivity`): rate `a (m - 1)` for classes of at most `m`
  (`compartment_contracts`), smaller for finer partitions (`card_class_le_of_refines`).
* *Channels* (`channelSensitivity`): rate `a D (N - 1)` (`channelSensitivity_eigen`).
* *Pools* (`poolSensitivity`): rate `∑ j, k j c j` (`poolSensitivity_eigen`).
-/

open MeasureTheory ProbabilityTheory

section Ladder

variable {ι : Type*} [DecidableEq ι] {J : Finset ι}

/-- Summing over everyone but oneself. -/
private theorem sum_ite_self_zero (f : ι → ℝ) (i : ι) :
    ∑ j ∈ J, (if i = j then 0 else f j) = ∑ j ∈ J, f j - if i ∈ J then f i else 0 := by
  have h : ∀ j, (if i = j then 0 else f j) = f j - (if i = j then f j else 0) := fun j => by
    split_ifs <;> simp
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq]

/-! ## Identical individuals -/

/-- Every individual has the same sensitivity `a` to every other. -/
def identicalSensitivity (a : ℝ) : ι → ι → ℝ :=
  fun i j => if i = j then 0 else a

/-- With identical sensitivities among `N` individuals, the uniform weights are an eigenvector with
    eigenvalue `a (N - 1)`: perturbations fade at that rate when it is below `1`, and never fade
    when it is `1` or more. More individuals, of any species, destabilize. -/
theorem identicalSensitivity_eigen (a : ℝ) {i : ι} (hi : i ∈ J) :
    ∑ j ∈ J, identicalSensitivity a i j = a * (J.card - 1) := by
  simp only [identicalSensitivity]
  rw [sum_ite_self_zero (fun _ => a), ite_eq_left hi, Finset.sum_const, nsmul_eq_mul]
  ring

/-! ## Budgets -/

/-- When each of `N` individuals divides a budget `b` among the `N - 1` others, perturbations fade
    at rate `b`, whatever the number of individuals. -/
theorem identicalSensitivity_budget (b : ℝ) (h : 2 ≤ J.card) {i : ι} (hi : i ∈ J) :
    ∑ j ∈ J, identicalSensitivity (b / (J.card - 1)) i j = b := by
  rw [identicalSensitivity_eigen _ hi]
  have : (J.card : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ J.card := by exact_mod_cast h
    linarith
  field_simp

/-! ## Individual variation in sensitivity and effect -/

/-- Individual `i` responds to individual `j` with sensitivity `s i` times effect `e j`. -/
def sensitivityEffect (s e : ι → ℝ) : ι → ι → ℝ :=
  fun i j => if i = j then 0 else s i * e j

/-- The weights that sensitivities and effects contract. -/
noncomputable def sensitivityWeight (s e : ι → ℝ) (r : ℝ) (i : ι) : ℝ :=
  s i / (r + s i * e i)

omit [DecidableEq ι] in
/-- The weights are not negative. -/
theorem sensitivityWeight_nonneg {s e : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (he : ∀ i, 0 ≤ e i) {r : ℝ}
    (hr : 0 ≤ r) (i : ι) : 0 ≤ sensitivityWeight s e r i :=
  div_nonneg (hs i) (add_nonneg hr (mul_nonneg (hs i) (he i)))

/-- The weighted sum of the sensitivities of an individual, when those outside `J` have no
    effect. -/
private theorem sum_sensitivityEffect_mul {s e : ι → ℝ} (hJ : ∀ j ∉ J, e j = 0) (r : ℝ) (i : ι) :
    ∑ j ∈ J, sensitivityEffect s e i j * sensitivityWeight s e r j =
      s i * (∑ j ∈ J, s j * e j / (r + s j * e j) - s i * e i / (r + s i * e i)) := by
  have hq : ∀ j, s i * e j * sensitivityWeight s e r j =
      s i * (s j * e j / (r + s j * e j)) := fun j => by
    unfold sensitivityWeight
    ring
  have hi : (if i ∈ J then s i * (s i * e i / (r + s i * e i)) else 0) =
      s i * (s i * e i / (r + s i * e i)) := by
    split_ifs with h
    · rfl
    · rw [hJ i h, mul_zero, zero_div, mul_zero]
  simp only [sensitivityEffect, ite_mul, zero_mul]
  rw [sum_ite_self_zero (fun j => s i * e j * sensitivityWeight s e r j)]
  simp only [hq]
  rw [hi, ← Finset.mul_sum, mul_sub]

omit [DecidableEq ι] in
/-- The weight of an individual, from its share of the threshold. -/
private theorem mul_sensitivityWeight {s e : ι → ℝ} {r : ℝ} {i : ι} (h : 0 < r + s i * e i) :
    r * sensitivityWeight s e r i = s i * (1 - s i * e i / (r + s i * e i)) := by
  unfold sensitivityWeight
  field_simp [h.ne']
  ring

/-- **Variation in sensitivity and effect.** Among individuals `J` who alone have effects,
    perturbations fade at rate `r > 0` when `∑ j ∈ J, s j e j / (r + s j e j) ≤ 1`. An individual
    without effect, such as one that is not alive, adds nothing to the sum. -/
theorem sensitivityEffect_contracts {s e : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (he : ∀ i, 0 ≤ e i)
    (hJ : ∀ j ∉ J, e j = 0) {r : ℝ} (hr : 0 < r)
    (hF : ∑ j ∈ J, s j * e j / (r + s j * e j) ≤ 1) (i : ι) :
    ∑ j ∈ J, sensitivityEffect s e i j * sensitivityWeight s e r j ≤
      r * sensitivityWeight s e r i := by
  rw [sum_sensitivityEffect_mul hJ,
    mul_sensitivityWeight (add_pos_of_pos_of_nonneg hr (mul_nonneg (hs i) (he i)))]
  exact mul_le_mul_of_nonneg_left (by linarith) (hs i)

/-- At the threshold, the weights are an eigenvector: when `∑ j ∈ J, s j e j / (r + s j e j) = 1`,
    the sensitivities have eigenvalue `r`, and perturbations along the weights never fade when
    `r ≥ 1`. The rate is sharp. -/
theorem sensitivityEffect_eigen {s e : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (he : ∀ i, 0 ≤ e i)
    (hJ : ∀ j ∉ J, e j = 0) {r : ℝ} (hr : 0 < r)
    (hF : ∑ j ∈ J, s j * e j / (r + s j * e j) = 1) (i : ι) :
    ∑ j ∈ J, sensitivityEffect s e i j * sensitivityWeight s e r j =
      r * sensitivityWeight s e r i := by
  rw [sum_sensitivityEffect_mul hJ,
    mul_sensitivityWeight (add_pos_of_pos_of_nonneg hr (mul_nonneg (hs i) (he i))), hF]

/-- `p ↦ p / (r + p)` lies below its tangents: the inequality behind the stabilizing effect of
    variation. -/
private theorem div_add_le_tangent {r p m : ℝ} (hr : 0 < r) (hp : 0 ≤ p) (hm : 0 ≤ m) :
    p / (r + p) ≤ m / (r + m) + r / (r + m) ^ 2 * (p - m) := by
  have h1 : 0 < r + p := by linarith
  have h2 : 0 < r + m := by linarith
  have key : m / (r + m) + r / (r + m) ^ 2 * (p - m) - p / (r + p) =
      r * (p - m) ^ 2 / ((r + p) * (r + m) ^ 2) := by
    field_simp
    ring
  have : 0 ≤ r * (p - m) ^ 2 / ((r + p) * (r + m) ^ 2) := by positivity
  linarith

/-- `p ↦ p / (r + p)` is concave on the nonnegative reals. -/
private theorem concaveOn_div_add {r : ℝ} (hr : 0 < r) :
    ConcaveOn ℝ (Set.Ici 0) fun p : ℝ => p / (r + p) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx0 : (0 : ℝ) ≤ x := hx
  have hy0 : (0 : ℝ) ≤ y := hy
  have hm : (0 : ℝ) ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)
  have h1 := mul_le_mul_of_nonneg_left (div_add_le_tangent hr hx0 hm) ha
  have h2 := mul_le_mul_of_nonneg_left (div_add_le_tangent hr hy0 hm) hb
  have hb' : b = 1 - a := by linarith
  simp only [smul_eq_mul]
  have e : a * ((a * x + b * y) / (r + (a * x + b * y)) +
        r / (r + (a * x + b * y)) ^ 2 * (x - (a * x + b * y))) +
      b * ((a * x + b * y) / (r + (a * x + b * y)) +
        r / (r + (a * x + b * y)) ^ 2 * (y - (a * x + b * y))) =
      (a * x + b * y) / (r + (a * x + b * y)) := by
    subst hb'
    ring
  linarith

omit [DecidableEq ι] in
/-- The mean of values in a convex set is in the set, and a concave function of the values has at
    most `N` times its value at their mean as sum (Jensen's inequality). -/
private theorem sum_le_card_mul_of_concaveOn (hJ : J.Nonempty) {C : Set ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ C f) {u : ι → ℝ} (hu : ∀ i ∈ J, u i ∈ C) :
    (∑ i ∈ J, u i) / J.card ∈ C ∧
      ∑ i ∈ J, f (u i) ≤ J.card * f ((∑ i ∈ J, u i) / J.card) := by
  have hN : (0 : ℝ) < J.card := Nat.cast_pos.mpr hJ.card_pos
  have hone : ∑ _i ∈ J, (1 : ℝ) / J.card = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hN.ne']
  have hmean : ∑ i ∈ J, ((1 : ℝ) / J.card) • u i = (∑ i ∈ J, u i) / J.card := by
    simp only [smul_eq_mul, ← Finset.mul_sum]
    ring
  have hmem := hf.1.sum_mem (t := J) (w := fun _ => (1 : ℝ) / J.card) (z := u)
    (fun _ _ => by positivity) hone hu
  have hle := hf.le_map_sum (t := J) (w := fun _ => (1 : ℝ) / J.card) (p := u)
    (fun _ _ => by positivity) hone hu
  rw [hmean] at hmem hle
  refine ⟨hmem, ?_⟩
  simp only [smul_eq_mul, ← Finset.mul_sum] at hle
  have := mul_le_mul_of_nonneg_left hle hN.le
  rwa [← mul_assoc, mul_one_div_cancel hN.ne', one_mul] at this

/-- **Individual variation is stabilizing.** With products `p i = s i * e i` of sensitivity and
    effect among `N` individuals, if the community of identical individuals with the mean product
    contracts at rate `r`, `(N - 1) * mean p ≤ r`, so does the community with varied individuals.
    For a given mean, identical individuals are the least stable. -/
theorem sensitivityEffect_contracts_of_mean {s e : ι → ℝ} (hs : ∀ i, 0 ≤ s i)
    (he : ∀ i, 0 ≤ e i) (hJ : ∀ j ∉ J, e j = 0) {r : ℝ} (hr : 0 < r)
    (hmean : (J.card - 1) * ((∑ i ∈ J, s i * e i) / J.card) ≤ r) (i : ι) :
    ∑ j ∈ J, sensitivityEffect s e i j * sensitivityWeight s e r j ≤
      r * sensitivityWeight s e r i := by
  refine sensitivityEffect_contracts hs he hJ hr ?_ i
  rcases J.eq_empty_or_nonempty with rfl | hne
  · simp
  have hp : ∀ j ∈ J, s j * e j ∈ Set.Ici (0 : ℝ) := fun j _ => mul_nonneg (hs j) (he j)
  obtain ⟨hm0, hle⟩ := sum_le_card_mul_of_concaveOn hne (concaveOn_div_add hr) hp
  refine hle.trans ?_
  have hm0' : (0 : ℝ) ≤ (∑ i ∈ J, s i * e i) / J.card := hm0
  rw [← mul_div_assoc, div_le_one (by linarith)]
  linarith

/-! ## Environmental variance -/

/-- **Nonlinear plasticity.** Let `N` individuals who count equally respond with sensitivities
    `g (u i)` to the drivers `u i` that they draw. When `x ↦ g x / (r + g x)` is concave on a
    convex set holding the draws, variance in the draws never destabilizes: if individuals all at
    the mean draw contract at rate `r`, so do individuals with varied draws. -/
theorem concavePlasticity_contracts (hne : J.Nonempty) {e u : ι → ℝ} (he₁ : ∀ j ∈ J, e j = 1)
    (he₀ : ∀ j ∉ J, e j = 0) {g : ℝ → ℝ} {C : Set ℝ} {r : ℝ} (hr : 0 < r)
    (hconc : ConcaveOn ℝ C fun x => g x / (r + g x)) (hg : ∀ x ∈ C, 0 ≤ g x)
    (hu : ∀ i, u i ∈ C) (hmean : (J.card - 1) * g ((∑ i ∈ J, u i) / J.card) ≤ r) (i : ι) :
    ∑ j ∈ J, sensitivityEffect (fun i => g (u i)) e i j *
        sensitivityWeight (fun i => g (u i)) e r j ≤
      r * sensitivityWeight (fun i => g (u i)) e r i := by
  have he : ∀ j, 0 ≤ e j := fun j => by
    by_cases hj : j ∈ J
    · exact (he₁ j hj).symm ▸ zero_le_one
    · exact (he₀ j hj).ge
  refine sensitivityEffect_contracts (fun i => hg _ (hu i)) he he₀ hr ?_ i
  obtain ⟨hmem, hle⟩ := sum_le_card_mul_of_concaveOn hne hconc fun i _ => hu i
  have hsum : ∑ j ∈ J, g (u j) * e j / (r + g (u j) * e j) = ∑ j ∈ J, g (u j) / (r + g (u j)) :=
    Finset.sum_congr rfl fun j hj => by rw [he₁ j hj, mul_one]
  rw [hsum]
  refine hle.trans ?_
  have := hg _ hmem
  rw [← mul_div_assoc, div_le_one (by linarith)]
  linarith

omit [DecidableEq ι] in
/-- `p ↦ p / (r + p)` increases on the nonnegative reals. -/
private theorem div_add_mono {r : ℝ} (hr : 0 < r) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    p / (r + p) ≤ q / (r + q) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hpq hr.le]

/-- **Concave plasticity.** When sensitivities respond to the drivers drawn through a concave,
    nonnegative plasticity `g`, variance in the draws never destabilizes. -/
theorem concavePlasticity_contracts_of_concaveOn (hne : J.Nonempty) {e u : ι → ℝ}
    (he₁ : ∀ j ∈ J, e j = 1) (he₀ : ∀ j ∉ J, e j = 0) {g : ℝ → ℝ} {C : Set ℝ} {r : ℝ}
    (hr : 0 < r) (hconc : ConcaveOn ℝ C g) (hg : ∀ x ∈ C, 0 ≤ g x) (hu : ∀ i, u i ∈ C)
    (hmean : (J.card - 1) * g ((∑ i ∈ J, u i) / J.card) ≤ r) (i : ι) :
    ∑ j ∈ J, sensitivityEffect (fun i => g (u i)) e i j *
        sensitivityWeight (fun i => g (u i)) e r j ≤
      r * sensitivityWeight (fun i => g (u i)) e r i := by
  refine concavePlasticity_contracts hne he₁ he₀ hr ⟨hconc.1, fun x hx y hy a b ha hb hab => ?_⟩
    hg hu hmean i
  exact ((concaveOn_div_add hr).2 (Set.mem_Ici.mpr (hg x hx)) (Set.mem_Ici.mpr (hg y hy)) ha hb
    hab).trans (div_add_mono hr (add_nonneg (smul_nonneg ha (hg x hx)) (smul_nonneg hb (hg y hy)))
      (hconc.2 hx hy ha hb hab))

/-- **Linear plasticity.** When sensitivities respond linearly to the drivers that individuals
    draw, `s i = g₀ + β * u i`, variance in the draws never destabilizes: the case of concave
    plasticity without curvature. -/
theorem linearPlasticity_contracts (hne : J.Nonempty) {e u : ι → ℝ} (he₁ : ∀ j ∈ J, e j = 1)
    (he₀ : ∀ j ∉ J, e j = 0) {g₀ β : ℝ} (hs : ∀ i, 0 ≤ g₀ + β * u i) {r : ℝ} (hr : 0 < r)
    (hmean : (J.card - 1) * (g₀ + β * ((∑ i ∈ J, u i) / J.card)) ≤ r) (i : ι) :
    ∑ j ∈ J, sensitivityEffect (fun i => g₀ + β * u i) e i j *
        sensitivityWeight (fun i => g₀ + β * u i) e r j ≤
      r * sensitivityWeight (fun i => g₀ + β * u i) e r i := by
  have hline : ∀ x y a b : ℝ, a + b = 1 →
      g₀ + β * (a * x + b * y) = a * (g₀ + β * x) + b * (g₀ + β * y) := fun x y a b hab => by
    linear_combination (-g₀) * hab
  refine concavePlasticity_contracts_of_concaveOn hne he₁ he₀ (g := fun x => g₀ + β * x)
    (C := {x | 0 ≤ g₀ + β * x}) hr ⟨fun x hx y hy a b ha hb hab => ?_,
      fun x _ y _ a b _ _ hab => ?_⟩ (fun x hx => hx) hs hmean i
  · change 0 ≤ g₀ + β * (a * x + b * y)
    rw [hline x y a b hab]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  · exact (hline x y a b hab).ge

/-! ## Compartments -/

/-- Individuals interact only within classes of `c`, such as life stages with different niches. -/
def compartmentSensitivity {κ : Type*} [DecidableEq κ] (c : ι → κ) (a : ℝ) : ι → ι → ℝ :=
  fun i j => if c i = c j ∧ i ≠ j then a else 0

/-- Within compartments, an individual's sensitivities sum to `a` times the number of others in
    its class. -/
theorem sum_compartmentSensitivity {κ : Type*} [DecidableEq κ] (c : ι → κ) (a : ℝ) {i : ι}
    (hi : i ∈ J) :
    ∑ j ∈ J, compartmentSensitivity c a i j = a * ((J.filter fun j => c j = c i).card - 1) := by
  simp only [compartmentSensitivity]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hset : (J.filter fun j => c i = c j ∧ i ≠ j) = (J.filter fun j => c j = c i).erase i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨h0, h1, h2⟩; exact ⟨Ne.symm h2, h0, h1.symm⟩
    · rintro ⟨h1, h0, h2⟩; exact ⟨h0, h2.symm, Ne.symm h1⟩
  have hmem : i ∈ J.filter fun j => c j = c i := Finset.mem_filter.mpr ⟨hi, rfl⟩
  rw [hset, Finset.card_erase_of_mem hmem, Nat.cast_sub (Finset.card_pos.mpr ⟨i, hmem⟩)]
  push_cast
  ring

/-- **Compartments stabilize.** When individuals interact only within classes of at most `m`
    members, such as life stages with separate niches, perturbations fade at rate `a (m - 1)`
    instead of `a (N - 1)`. -/
theorem compartment_contracts {κ : Type*} [DecidableEq κ] (c : ι → κ) {a : ℝ} (ha : 0 ≤ a)
    {m : ℕ} {i : ι} (hi : i ∈ J) (hm : (J.filter fun j => c j = c i).card ≤ m) :
    ∑ j ∈ J, compartmentSensitivity c a i j ≤ a * (m - 1) := by
  rw [sum_compartmentSensitivity c a hi]
  have h : ((J.filter fun j => c j = c i).card : ℝ) ≤ m := by exact_mod_cast hm
  exact mul_le_mul_of_nonneg_left (by linarith) ha

omit [DecidableEq ι] in
/-- A finer partition, such as one that adds a niche axis that individuals must share to interact,
    has smaller classes. -/
theorem card_class_le_of_refines {κ κ' : Type*} [DecidableEq κ] [DecidableEq κ'] {c : ι → κ}
    {c' : ι → κ'} (h : ∀ i j, c' i = c' j → c i = c j) (i : ι) :
    (J.filter fun j => c' j = c' i).card ≤ (J.filter fun j => c j = c i).card :=
  Finset.card_le_card fun j hj => by
    simp only [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, h j i hj.2⟩

/-! ## More traits, or more stages that each depend on others -/

/-- Each of the `D` traits (or stages) of every individual responds with sensitivity `a` to each
    trait of every other individual. -/
def channelSensitivity {D : Type*} (a : ℝ) : ι × D → ι × D → ℝ :=
  fun p q => if p.1 = q.1 then 0 else a

/-- The channels from one individual to another add up: with `D` traits that each respond to every
    trait of the others with sensitivity `a`, an individual responds to another with sensitivity
    `a D`. -/
theorem sum_channelSensitivity {D : Type*} [Fintype D] (a : ℝ) (i j : ι) (d : D) :
    ∑ d', channelSensitivity a (i, d) (j, d') = identicalSensitivity (a * Fintype.card D) i j := by
  simp only [channelSensitivity, identicalSensitivity]
  split_ifs
  · simp
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- **More traits destabilize like more individuals.** With `D` traits that each respond to every
    trait of the `N - 1` others, the uniform weights are an eigenvector with eigenvalue
    `a D (N - 1)`: every trait adds response channels, as every individual does. -/
theorem channelSensitivity_eigen {D : Type*} [Fintype D] (a : ℝ) {p : ι × D} (hp : p.1 ∈ J) :
    ∑ q ∈ J ×ˢ Finset.univ, channelSensitivity a p q =
      a * (Fintype.card D * (J.card - 1)) := by
  rw [Finset.sum_product]
  simp only [sum_channelSensitivity a p.1 _ p.2]
  rw [identicalSensitivity_eigen _ hp]
  ring

/-! ## Interactions through a shared pool -/

/-- Individual `i` responds with sensitivity `c i` to a pool that individual `j` changes with impact
    `k j`, itself included. -/
def poolSensitivity (c k : ι → ℝ) : ι → ι → ℝ :=
  fun i j => c i * k j

omit [DecidableEq ι] in
/-- **Pools sum impacts.** Through a shared pool, the sensitivities have eigenvector `c` with
    eigenvalue `∑ j ∈ J, k j * c j`: the threshold grows with the number of individuals, and
    depends on individual variation only through the mean product of impact and sensitivity. -/
theorem poolSensitivity_eigen (c k : ι → ℝ) (i : ι) :
    ∑ j ∈ J, poolSensitivity c k i j * c j = (∑ j ∈ J, k j * c j) * c i := by
  simp only [poolSensitivity]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

end Ladder

/-! ## Shared and individual environmental variance -/

section Drivers

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Shared variance is not averaged out.** Each of `N` individuals contributes
    `α + β * (M + σ * U i)` to an aggregate, where `M` is the shared mean of a driver and `U i` the
    individual's own draw, as in `AbioticDistribution.conditions`. When the shared mean and the
    draws are pairwise independent, the variance of the aggregate is
    `(N β)² Var M + (β σ)² ∑ Var (U i)`: the shared part grows as `N²` and the individual part as
    `N`, so that more individuals average out individual variance but not shared variance. -/
theorem variance_sum_drivers [IsProbabilityMeasure μ] {M : Ω → ℝ} {U : ι → Ω → ℝ}
    (hM : MemLp M 2 μ) (hU : ∀ i, MemLp (U i) 2 μ)
    (hind : Pairwise fun o o' : Option ι => (o.elim M U) ⟂ᵢ[μ] (o'.elim M U)) (α β σ : ℝ) :
    Var[fun ω => ∑ i, (α + β * (M ω + σ * U i ω)); μ] =
      ((Fintype.card ι : ℝ) * β) ^ 2 * Var[M; μ] + (β * σ) ^ 2 * ∑ i, Var[U i; μ] := by
  set scale : Option ι → ℝ := fun o => o.elim ((Fintype.card ι : ℝ) * β) fun _ => β * σ
    with hscale
  set Y : Option ι → Ω → ℝ := fun o ω => scale o * o.elim M U ω with hY
  have hfun : (fun ω => ∑ i, (α + β * (M ω + σ * U i ω))) =
      fun ω => (∑ o ∈ Finset.univ, Y o) ω + (Fintype.card ι : ℝ) * α := by
    funext ω
    rw [Finset.sum_apply, Fintype.sum_option]
    have hsplit : ∑ i, (α + β * (M ω + σ * U i ω)) =
        ∑ _i : ι, α + ∑ _i : ι, β * M ω + ∑ i, β * σ * U i ω := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit]
    simp only [hY, hscale, Option.elim, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hmem : ∀ o ∈ Finset.univ, MemLp (Y o) 2 μ := fun o _ => by
    cases o with
    | none => exact hM.const_mul _
    | some i => exact (hU i).const_mul _
  have hindY : Set.Pairwise ↑(Finset.univ : Finset (Option ι)) fun o o' => Y o ⟂ᵢ[μ] Y o' :=
    fun o _ o' _ hoo' => (hind hoo').comp (φ := fun x => scale o * x) (ψ := fun x => scale o' * x)
      (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  have hsumMeas : AEStronglyMeasurable (∑ o ∈ Finset.univ, Y o) μ :=
    (memLp_finsetSum' _ hmem).aestronglyMeasurable
  rw [hfun, variance_add_const hsumMeas, IndepFun.variance_sum hmem hindY, Fintype.sum_option]
  simp only [hY, hscale, Option.elim, variance_const_mul, Finset.mul_sum]

end Drivers
