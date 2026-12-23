module

public import GELL.Ecology.LifeHistory
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Ageing and modes of reproduction

Hamilton's (1966) force of selection on reproduction at age `a` is `e^{-ra} l(a)`, which declines
with age. It weighs offspring that all count the same. Offspring produced by different modes do
not. An outcrossed offspring carries half of a diploid parent's genes, a selfed or clonal one all of
them (`diploidSystem_share`), which is the advantage of selfing that Fisher (1941) described; and
selfed offspring may be less viable, from inbreeding depression. The force of selection on
reproduction by mode `m` at age `a` is therefore `share m · v m · e^{-ra} l(a)`, with `v m` the
viability of offspring of mode `m` (`LifeHistory.modeForce`): it is the weight of such offspring in
fitness (`LifeHistory.fitness_eq_sum_modeForce`).

**Within a mode**, the force declines with age, as Hamilton found
(`LifeHistory.modeForce_antitone`).

**Across modes**, it can rise. Let an individual outcross at age `a` and reproduce alone at a later
age `b`, its offspring there losing a fraction `d` of their viability. In a stationary population
selection is stronger for reproduction at `b` than at `a` exactly when
`l(a) < 2 (1 - d) l(b)` (`LifeHistory.modeForce_outcrossed_lt_iff`). For clones, or for selfing
without inbreeding depression, it is enough that more than half of the individuals alive at `a` are
still alive at `b`. With inbreeding depression of one half or more, the threshold beyond which
selection opposes selfing (Lloyd 1979), it never happens
(`LifeHistory.modeForce_le_modeForce_outcrossed`). A single late selfed clutch is worth more than
the same clutch outcrossed early under the same condition
(`LifeHistory.fitness_semelparous_outcrossed_lt_iff`). The force of selection on survival still
declines with age for every combination of modes (`LifeHistory.survivalForce_le`).

**Evolution.** Giaimo & Traulsen (2022) let fecundity at each age evolve by the breeder's equation,
each fecundity moving along its selection gradient while density dependence scales all of them to
keep the population stationary. The gradient of fitness with respect to the mean clutch of a
breeding event is the force of selection on reproduction by its mode at its age
(`LifeHistory.fitness_atAges_eq_sum_modeForce`). With such gradients `g j` (`fecundityStep`), this
evolution has one equilibrium, in which fecundity at each breeding event is
proportional to its gradient (`fecundityEquilibrium`), and every trajectory converges to it
(`abs_fecundityAfter_sub_le`, `tendsto_fecundityAfter`). At this equilibrium, fecundity is higher
at a later event of reproduction alone than at an earlier outcrossing event exactly when the force
of selection is (`fecundityEquilibrium_outcrossed_lt_iff`): fecundity that rises with age can be a
stable outcome, and so can a force of selection that rises with age. With one mode, the equilibrium
has fecundity proportional to survival, which declines with age, as they found
(`fecundityEquilibrium_antitone_of_mode`). For their other genetic effects, equilibria are ordered
as the selection gradients in the same way (`fecundity_lt_iff_of_weight_eq`).

## References

* Fisher, R. A. (1941). Average excess and average effect of a gene substitution. *Ann. Eugen.*
  11, 53–63.
* Giaimo, S. & Traulsen, A. (2022). The selection force weakens with age because ageing evolves
  and not vice versa. *Nat. Commun.* 13, 686.
* Hamilton, W. D. (1966). The moulding of senescence by natural selection. *J. Theor. Biol.* 12,
  12–45.
* Lloyd, D. G. (1979). Some reproductive factors affecting the selection of self-fertilization in
  plants. *Am. Nat.* 113, 67–79.
-/

open MeasureTheory Set Filter Topology

namespace LifeHistory

variable {D : Type*} (h : LifeHistory D)

/-! ## The force of selection on reproduction, by mode -/

/-- In a stationary population, Hamilton's force of selection on reproduction is survival. -/
theorem fecundityForce_zero (a : ℝ) : h.fecundityForce 0 a = h.survival a := by
  simp [fecundityForce]

/-- The force of selection on reproduction by mode `m` at age `a`: the weight in fitness of an
    offspring produced that way at that age. It is the share `share m` of the parent's genes that
    the offspring carries, times its viability `v m`, times Hamilton's `e^{-ra} l(a)`. -/
noncomputable def modeForce (share v : Mode → ℝ) (r : ℝ) (m : Mode) (a : ℝ) : ℝ :=
  share m * v m * h.fecundityForce r a

variable {share v : Mode → ℝ}

/-- Fitness weighs the offspring of each mode at each age by the force of selection on
    reproduction by that mode at that age. -/
theorem fitness_eq_sum_modeForce (share v : Mode → ℝ) (r : ℝ) :
    h.fitness (share * v) r = ∑ m, ∫ x,
      h.modeForce share v r m x * h.reproduction.meanClutch m x ∂(h.reproduction.events m) := by
  rw [fitness_eq_sum_fecundityForce]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [modeForce, Pi.mul_apply]
  ring

/-- Within a mode, the force of selection on reproduction declines with age in a population that
    is not shrinking (Hamilton 1966). -/
theorem modeForce_antitone {r : ℝ} (hr : 0 ≤ r) {m : Mode} (hm : 0 ≤ share m * v m) :
    Antitone (h.modeForce share v r m) :=
  fun _ _ hab => mul_le_mul_of_nonneg_left (h.fecundityForce_antitone hr hab) hm

/-- **Selection that strengthens with age.** Let a diploid outcross at age `a`, and produce
    offspring alone at age `b`, by a mode `m` that passes all of its genes, with an inbreeding
    depression `d` that is `0` for clones. The force of selection on reproduction is stronger at `b`
    than at `a` exactly when Hamilton's force at `a` is less than `2 (1 - d)` times what it is
    at `b`. -/
theorem modeForce_outcrossed_lt_iff (ho : share .outcrossed = 1 / 2) (hvo : v .outcrossed = 1)
    {m : Mode} (hm : share m = 1) {d : ℝ} (hd : v m = 1 - d) {r a b : ℝ} :
    h.modeForce share v r .outcrossed a < h.modeForce share v r m b ↔
      h.fecundityForce r a < 2 * (1 - d) * h.fecundityForce r b := by
  simp only [modeForce, ho, hvo, hm, hd]
  constructor <;> intro hlt <;> linarith

/-- **Inbreeding depression of one half or more reverses it.** When offspring produced alone lose at
    least half of their viability, the force of selection on their production is never stronger than
    the force on outcrossing at an earlier age, whatever the life history. -/
theorem modeForce_le_modeForce_outcrossed (ho : share .outcrossed = 1 / 2)
    (hvo : v .outcrossed = 1) {m : Mode} (hm : share m = 1) {d : ℝ} (hd : v m = 1 - d)
    (hhalf : 1 / 2 ≤ d) {r a b : ℝ} (hr : 0 ≤ r) (hab : a ≤ b) :
    h.modeForce share v r m b ≤ h.modeForce share v r .outcrossed a := by
  have h₀ : 0 ≤ h.fecundityForce r b :=
    mul_nonneg (Real.exp_pos _).le (h.survival.nonneg b)
  have h₁ := h.fecundityForce_antitone hr hab
  simp only [modeForce, ho, hvo, hm, hd]
  nlinarith

/-- **The selection gradients of the clutches are the forces of selection.** The fitness of an
    individual that breeds at finitely many ages is the sum, over its breeding events, of the
    force of selection on reproduction by the mode of the event at its age, times the mean
    clutch: fitness is linear in the mean clutches, and its gradient with respect to the mean
    clutch of an event is the force of selection there. These are the gradients along which
    fecundity evolves below. -/
theorem fitness_atAges_eq_sum_modeForce (l : Survival) (z : Age → D → ℝ)
    (ages : Mode → Finset Age) (hpos : ∀ m, ∀ a ∈ ages m, 0 < a) (κ : Mode → Age → PMF ℕ)
    (hκ : ∀ m a, Summable fun n : ℕ => (n : ℝ) * (κ m a n).toReal) (share v : Mode → ℝ) (r : ℝ) :
    (⟨l, Reproduction.atAges ages hpos κ hκ, z⟩ : LifeHistory D).fitness (share * v) r =
      ∑ m, ∑ a ∈ ages m,
        (⟨l, Reproduction.atAges ages hpos κ hκ, z⟩ : LifeHistory D).modeForce share v r m a *
          clutchMean (κ m a) := by
  rw [fitness_atAges]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [modeForce, fecundityForce, Pi.mul_apply]
  ring

/-- **A late selfed clutch against an early outcrossed one.** Take two diploids with the same
    survival and the same clutch, one that outcrosses once at age `a`, the other that reproduces
    alone once at age `b`, with an inbreeding depression `d`. In a stationary population the second
    has the higher fitness exactly when `l(a) < 2 (1 - d) l(b)`. -/
theorem fitness_semelparous_outcrossed_lt_iff (l : Survival) (z : Age → D → ℝ)
    (ho : share .outcrossed = 1 / 2) (hvo : v .outcrossed = 1) {m : Mode} (hm : share m = 1)
    {d : ℝ} (hd : v m = 1 - d) {a b : Age} (ha : 0 < a) (hb : 0 < b) {κ : PMF ℕ}
    (hκ : Summable fun n : ℕ => (n : ℝ) * (κ n).toReal) (hpos : 0 < clutchMean κ) :
    (⟨l, Reproduction.semelparous .outcrossed a ha κ hκ, z⟩ : LifeHistory D).fitness (share * v) 0 <
      (⟨l, Reproduction.semelparous m b hb κ hκ, z⟩ : LifeHistory D).fitness (share * v) 0 ↔
      l a < 2 * (1 - d) * l b := by
  rw [fitness_semelparous, fitness_semelparous]
  simp only [Pi.mul_apply, ho, hvo, hm, hd, neg_zero, zero_mul, Real.exp_zero, one_mul]
  rw [show 1 / 2 * 1 * (l a * clutchMean κ) = 1 / 2 * l a * clutchMean κ by ring,
    show (1 - d) * (l b * clutchMean κ) = (1 - d) * l b * clutchMean κ by ring,
    mul_lt_mul_iff_left₀ hpos]
  constructor <;> intro hlt <;> linarith

end LifeHistory

/-! ## The evolution of fecundity -/

section Recursion

variable {ι : Type*} [Fintype ι]

/-- One step of the evolution of fecundity under the breeder's equation with density dependence
    (Giaimo & Traulsen 2022, with additive effects): the fecundity `m j` of each breeding event
    moves by `c` times its selection gradient `g j`, then all are scaled so that fitness
    `∑ j, g j * m j` returns to `1`. -/
noncomputable def fecundityStep (g : ι → ℝ) (c : ℝ) (m : ι → ℝ) : ι → ℝ :=
  fun j => (m j + c * g j) / ∑ i, g i * (m i + c * g i)

/-- The equilibrium of the evolution of fecundity: fecundity proportional to the selection
    gradient, with fitness `1`. -/
noncomputable def fecundityEquilibrium (g : ι → ℝ) : ι → ℝ :=
  fun j => g j / ∑ i, g i ^ 2

/-- The fecundities after `n` steps from `m₀`, with a step size `c` that can depend on the current
    fecundities (through the generation time). -/
noncomputable def fecundityAfter (g : ι → ℝ) (c : (ι → ℝ) → ℝ) (m₀ : ι → ℝ) : ℕ → ι → ℝ
  | 0 => m₀
  | n + 1 => fecundityStep g (c (fecundityAfter g c m₀ n)) (fecundityAfter g c m₀ n)

private theorem sum_mul_add (g m : ι → ℝ) (c : ℝ) :
    ∑ i, g i * (m i + c * g i) = ∑ i, g i * m i + c * ∑ i, g i ^ 2 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Density dependence keeps the population stationary: after a step, fitness is `1`. -/
theorem sum_mul_fecundityStep {g m : ι → ℝ} {c : ℝ} (hden : ∑ i, g i * (m i + c * g i) ≠ 0) :
    ∑ j, g j * fecundityStep g c m j = 1 := by
  simp only [fecundityStep, mul_div_assoc', ← Finset.sum_div]
  exact div_self hden

/-- At the equilibrium, fitness is `1`. -/
theorem sum_mul_fecundityEquilibrium {g : ι → ℝ} (hg : 0 < ∑ i, g i ^ 2) :
    ∑ j, g j * fecundityEquilibrium g j = 1 := by
  simp only [fecundityEquilibrium, mul_div_assoc', ← Finset.sum_div, ← sq]
  exact div_self hg.ne'

/-- **Each step brings fecundity closer to the equilibrium.** In a stationary population, a step
    of size `c` divides the distance of every fecundity to its equilibrium by
    `1 + c ∑ i, g i ^ 2`. -/
theorem fecundityStep_sub_equilibrium {g m : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hg : 0 < ∑ i, g i ^ 2) (hm : ∑ i, g i * m i = 1) (j : ι) :
    fecundityStep g c m j - fecundityEquilibrium g j =
      (m j - fecundityEquilibrium g j) / (1 + c * ∑ i, g i ^ 2) := by
  have hpos : 0 < 1 + c * ∑ i, g i ^ 2 := by positivity
  simp only [fecundityStep, fecundityEquilibrium, sum_mul_add, hm]
  field_simp
  ring

/-- The equilibrium is a fixed point of every step. -/
theorem fecundityStep_equilibrium {g : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (hg : 0 < ∑ i, g i ^ 2) :
    fecundityStep g c (fecundityEquilibrium g) = fecundityEquilibrium g := by
  funext j
  have := fecundityStep_sub_equilibrium hc hg (sum_mul_fecundityEquilibrium hg) j
  rw [sub_self, zero_div] at this
  linarith

/-- The population stays stationary along the evolution of fecundity. -/
theorem sum_mul_fecundityAfter {g : ι → ℝ} {c : (ι → ℝ) → ℝ} (hc : ∀ m, 0 ≤ c m)
    (hg : 0 < ∑ i, g i ^ 2) {m₀ : ι → ℝ} (hm₀ : ∑ i, g i * m₀ i = 1) (n : ℕ) :
    ∑ i, g i * fecundityAfter g c m₀ n i = 1 := by
  induction n with
  | zero => exact hm₀
  | succ n ih =>
    refine sum_mul_fecundityStep ?_
    rw [sum_mul_add, ih]
    have := mul_nonneg (hc (fecundityAfter g c m₀ n)) hg.le
    linarith

/-- **Fecundity converges to the equilibrium from every stationary start.** With steps of size at
    least `c₀`, the distance of every fecundity to its equilibrium shrinks by
    `1 / (1 + c₀ ∑ i, g i ^ 2)` at every step. -/
theorem abs_fecundityAfter_sub_le {g : ι → ℝ} {c : (ι → ℝ) → ℝ} {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hc : ∀ m, c₀ ≤ c m) (hg : 0 < ∑ i, g i ^ 2) {m₀ : ι → ℝ} (hm₀ : ∑ i, g i * m₀ i = 1)
    (n : ℕ) (j : ι) :
    |fecundityAfter g c m₀ n j - fecundityEquilibrium g j| ≤
      (1 / (1 + c₀ * ∑ i, g i ^ 2)) ^ n * |m₀ j - fecundityEquilibrium g j| := by
  have hc' : ∀ m, 0 ≤ c m := fun m => hc₀.trans (hc m)
  induction n with
  | zero => simp [fecundityAfter]
  | succ n ih =>
    have hpos₀ : 0 < 1 + c₀ * ∑ i, g i ^ 2 := by positivity
    have hle : 1 + c₀ * ∑ i, g i ^ 2 ≤ 1 + c (fecundityAfter g c m₀ n) * ∑ i, g i ^ 2 := by
      have := mul_le_mul_of_nonneg_right (hc (fecundityAfter g c m₀ n)) hg.le
      linarith
    have hpos : 0 < 1 + c (fecundityAfter g c m₀ n) * ∑ i, g i ^ 2 := hpos₀.trans_le hle
    show |fecundityStep g (c (fecundityAfter g c m₀ n)) (fecundityAfter g c m₀ n) j -
      fecundityEquilibrium g j| ≤ _
    rw [fecundityStep_sub_equilibrium (hc' _) hg (sum_mul_fecundityAfter hc' hg hm₀ n) j,
      abs_div, abs_of_pos hpos, pow_succ]
    calc |fecundityAfter g c m₀ n j - fecundityEquilibrium g j| /
          (1 + c (fecundityAfter g c m₀ n) * ∑ i, g i ^ 2)
        ≤ |fecundityAfter g c m₀ n j - fecundityEquilibrium g j| / (1 + c₀ * ∑ i, g i ^ 2) :=
          div_le_div_of_nonneg_left (abs_nonneg _) hpos₀ hle
      _ ≤ (1 / (1 + c₀ * ∑ i, g i ^ 2)) ^ n * |m₀ j - fecundityEquilibrium g j| /
          (1 + c₀ * ∑ i, g i ^ 2) := div_le_div_of_nonneg_right ih hpos₀.le
      _ = (1 / (1 + c₀ * ∑ i, g i ^ 2)) ^ n * (1 / (1 + c₀ * ∑ i, g i ^ 2)) *
          |m₀ j - fecundityEquilibrium g j| := by ring

/-- With steps of size at least `c₀ > 0`, the fecundity of every breeding event tends to its
    equilibrium. -/
theorem tendsto_fecundityAfter {g : ι → ℝ} {c : (ι → ℝ) → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hc : ∀ m, c₀ ≤ c m) (hg : 0 < ∑ i, g i ^ 2) {m₀ : ι → ℝ} (hm₀ : ∑ i, g i * m₀ i = 1)
    (j : ι) :
    Tendsto (fun n => fecundityAfter g c m₀ n j) atTop (𝓝 (fecundityEquilibrium g j)) := by
  have hpos : 0 < c₀ * ∑ i, g i ^ 2 := mul_pos hc₀ hg
  have hlt : 1 / (1 + c₀ * ∑ i, g i ^ 2) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have h0 : Tendsto (fun n : ℕ => (1 / (1 + c₀ * ∑ i, g i ^ 2)) ^ n *
      |m₀ j - fecundityEquilibrium g j|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt).mul_const
      |m₀ j - fecundityEquilibrium g j|
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h0
  rw [Real.dist_eq]
  exact abs_fecundityAfter_sub_le hc₀.le hc hg hm₀ n j

/-- At the equilibrium, fecundities are ordered as their selection gradients. -/
theorem fecundityEquilibrium_lt_iff {g : ι → ℝ} (hg : 0 < ∑ i, g i ^ 2) {j k : ι} :
    fecundityEquilibrium g j < fecundityEquilibrium g k ↔ g j < g k :=
  div_lt_div_iff_of_pos_right hg

omit [Fintype ι] in
/-- Other genetic effects. When genetic variation acts on a function `f` of fecundity, as in
    Giaimo & Traulsen (2022), the equilibria of the evolution of fecundity are the fecundities
    `n` at which `w (n j) = c * g j` for some `c > 0`, with `w n = n * f' n ^ 2`. Whenever `w`
    increases with fecundity, the case in which they find ageing with a single mode, fecundities
    at such an equilibrium are ordered as their selection gradients: this is the monotonicity of
    `w`, nothing more. -/
theorem fecundity_lt_iff_of_weight_eq {w : ℝ → ℝ} (hw : StrictMono w) {n g : ι → ℝ} {c : ℝ}
    (hc : 0 < c) (heq : ∀ j, w (n j) = c * g j) {j k : ι} : n j < n k ↔ g j < g k := by
  rw [← hw.lt_iff_lt, heq j, heq k, mul_lt_mul_iff_right₀ hc]

/-- **Fecundity that rises with age can be a stable outcome.** Take the breeding events `ev` of a
    diploid, each with its mode and its age, and let their fecundities evolve along the forces of
    selection in a stationary population. At the equilibrium that every trajectory approaches,
    fecundity is higher at an event of reproduction alone, with an inbreeding depression `d`, than
    at an outcrossing event exactly when survival to the second is less than `2 (1 - d)` times
    survival to the first, however much later the first comes. -/
theorem fecundityEquilibrium_outcrossed_lt_iff {D : Type*} (h : LifeHistory D)
    {share v : Mode → ℝ} (ho : share .outcrossed = 1 / 2) (hvo : v .outcrossed = 1) {m : Mode}
    (hm : share m = 1) {d : ℝ} (hd : v m = 1 - d) (ev : ι → Mode × Age) {j k : ι}
    (hj : (ev j).1 = .outcrossed) (hk : (ev k).1 = m)
    (hg : 0 < ∑ i, h.modeForce share v 0 (ev i).1 (ev i).2 ^ 2) :
    fecundityEquilibrium (fun i => h.modeForce share v 0 (ev i).1 (ev i).2) j <
      fecundityEquilibrium (fun i => h.modeForce share v 0 (ev i).1 (ev i).2) k ↔
      h.survival (ev j).2 < 2 * (1 - d) * h.survival (ev k).2 := by
  rw [fecundityEquilibrium_lt_iff hg, hj, hk, h.modeForce_outcrossed_lt_iff ho hvo hm hd,
    h.fecundityForce_zero, h.fecundityForce_zero]

/-- With a single mode, equilibrium fecundity declines with age, as survival does: ageing, as
    Giaimo & Traulsen (2022) found. -/
theorem fecundityEquilibrium_antitone_of_mode {D : Type*} (h : LifeHistory D)
    {share v : Mode → ℝ} {m : Mode} (hm : 0 ≤ share m * v m) (age : ι → Age)
    (hg : 0 < ∑ i, h.modeForce share v 0 m (age i) ^ 2) {j k : ι} (hjk : age j ≤ age k) :
    fecundityEquilibrium (fun i => h.modeForce share v 0 m (age i)) k ≤
      fecundityEquilibrium (fun i => h.modeForce share v 0 m (age i)) j :=
  div_le_div_of_nonneg_right (h.modeForce_antitone le_rfl hm hjk) hg.le

end Recursion
