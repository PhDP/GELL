module

public import GELL.Ecology.Stability.Native
public import GELL.Mathematics.Relaxation

@[expose] public section

/-!
# Loops through a pool

Individuals that respond to a pool, and change it, respond to each other and to themselves through
it: a resource they take, a substance they release, the heat they give off. This is the last rung
of the stability ladder (`GELL.Ecology.Stability.Ladder`). The pool follows its own equation
(`LinearPools`): it is supplied, it decays, and those alive release into it and take a share of it.

**Perturbations.** A perturbation changes the level of the pool in the history of the ecosystem up
to a time `t₀`, by any amount. After `t₀`, the individuals and the pool produce the rest together,
and stability is whether two histories converge. Any time can be the initial time
(`LinearPools.followsRule_of_le`), and the equations can be solved along every continuation
(`Ecosystem.Continues.hasRates`).

**What a pool remembers.** An impact on the pool lasts for a time `1 / l`, where `l` is the share of
the pool lost per unit of time. The sensitivity of the traits of `i` to those of `j` is the impact
of `j`, times the sensitivity of `i`, times that time: the structure `poolSensitivity` of the
ladder (`Ecosystem.dist_develop_responseToPool_le`).

**The gain of the loop.** The pool loses a difference in its level at its loss rate. The same
difference changes what those alive do to the pool, a delay later. The gain of the loop is the
ratio of the second to the first (`Ecosystem.PoolLoop`). When it is at most `r ≤ 1`, a difference
never grows, and over every time `δ + L` it is multiplied by at most `r + (1 - r) e^{-l L}`
(`Ecosystem.PoolLoop.abs_sub_le`). When `r < 1`, it vanishes (`Ecosystem.tendsto_levelsAlong_sub`),
and so do the differences between the traits that follow the pool (`Ecosystem.dist_snd_le`).
* *Impacts add up.* With sensitivities `c` and impacts `k`, the gain is `∑ j, k j c j / l`, summed
  over those alive (`Ecosystem.poolLoop_of_sensitivity`). It grows with their number, as when
  they respond to a sum, unless the losses of the pool grow too.
* *Those who take from the pool speed its return.* When a difference in the level changes the impact
  of each individual by at most the fraction `r` of what it takes of that difference, the gain is
  at most `r`, whatever the number of individuals, their species, their genomes and their lives
  (`Ecosystem.poolLoop_of_uptake`). Nothing has to be divided among them, as in a budget: each
  individual that strengthens the loop adds as much to the losses of the pool.

Survival does not respond here: these results, as those of `GELL.Ecology.Stability.Native`, are
about the traits of those alive and the level of the pool, not about the number of individuals.
-/

open Trajectory Filter Topology MeasureTheory

variable {S K P D ι : Type*} {G : S → Type*}

/-! ## Pools from one time to another -/

namespace LinearPools

variable (lp : LinearPools S K P D)

/-- What the pool `q` gains, and the share of it that is lost, can be accumulated from time `t₀` to
    `T`, for the mean drivers `κ` and the census `c` over time. -/
def HasRates (κ : Time → K → ℝ) (c : Time → Census S D) (q : P) (t₀ T : Time) : Prop :=
  IntervalIntegrable (fun u => lp.gain (κ u) (c u) q) volume t₀ T ∧
    IntervalIntegrable (fun u => lp.loss (κ u) (c u) q) volume t₀ T

variable {lp} {κ : Time → K → ℝ} {c : Time → Census S D} {q : P} {t₀ T : Time}
  {R₀ : Time → P → ℝ}

/-- Rates that can be accumulated over a time can be over any part of it. -/
theorem HasRates.mono {s t : Time} (h : lp.HasRates κ c q t₀ T) (hs : t₀ ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) : lp.HasRates κ c q s t := by
  have hsub : Set.uIcc s t ⊆ Set.uIcc t₀ T := by
    rw [Set.uIcc_of_le hst, Set.uIcc_of_le (hs.trans (hst.trans ht))]
    exact Set.Icc_subset_Icc hs ht
  exact ⟨h.1.mono_set hsub, h.2.mono_set hsub⟩

/-- The level of a pool is the one reached at any earlier time, relaxed since. -/
theorem rule_eq_relaxation {s t : Time} (hs : t₀ ≤ s) (hst : s ≤ t)
    (h : lp.HasRates κ c q t₀ t) :
    lp.rule κ t₀ R₀ c t q = relaxation (fun u => lp.gain (κ u) (c u) q)
      (fun u => lp.loss (κ u) (c u) q) s (lp.rule κ t₀ R₀ c s q) t := by
  have h₁ := h.mono le_rfl hs hst
  have h₂ := h.mono hs hst le_rfl
  rw [lp.rule_of_ge κ t₀ R₀ c hs, lp.rule_of_ge κ t₀ R₀ c (hs.trans hst)]
  exact (relaxation_relaxation h₁.1 h₂.1 h₁.2 h₂.2).symm

/-- A level that starts at most `B`, and whose gains are at most `B` times its losses, stays at most
    `B`. -/
theorem rule_le {t B : ℝ} (hR₀ : ∀ u ≤ t₀, R₀ u q ≤ B)
    (hB : ∀ u, t₀ < u → u ≤ t → lp.gain (κ u) (c u) q ≤ B * lp.loss (κ u) (c u) q)
    (h : t₀ ≤ t → lp.HasRates κ c q t₀ t) : lp.rule κ t₀ R₀ c t q ≤ B := by
  rcases le_total t t₀ with ht | ht
  · rw [lp.rule_of_le κ t₀ R₀ c ht]
    exact hR₀ t ht
  · rw [lp.rule_of_ge κ t₀ R₀ c ht]
    exact relaxation_le ht (h ht).1 (h ht).2 hB (hR₀ t₀ le_rfl)

/-- **Any time can be the initial time.** An ecosystem whose pools follow their equations from time
    `t₀` follows them from any later time `t₁`, its own past levels being the history. -/
theorem followsRule_of_le {E : Ecosystem S G K P D ι} {t₁ : Time}
    (h : E.FollowsRule (lp.rule κ t₀ R₀)) (ht : t₀ ≤ t₁)
    (hrates : ∀ p t, t₁ ≤ t → lp.HasRates κ E.census p t₀ t) :
    E.FollowsRule (lp.rule κ t₁ E.pools) := by
  have hpools : E.pools = lp.rule κ t₀ R₀ E.census := h
  change E.pools = lp.rule κ t₁ E.pools E.census
  funext t p
  rcases le_total t t₁ with h₁ | h₁
  · rw [lp.rule_of_le κ t₁ E.pools E.census h₁]
  · rw [lp.rule_of_ge κ t₁ E.pools E.census h₁, hpools]
    exact rule_eq_relaxation ht h₁ (hrates p t h₁)

end LinearPools

namespace Ecosystem

variable (E : Ecosystem S G K P D ι) {base : ι → LifeHistoryProgram S G K P D}
  {lp : LinearPools S K P D} {κ : Time → K → ℝ} {q : P} {δ : ℝ} {t₀ T : Time}
  {R₀ R₀' : Time → P → ℝ} {x y : Time → ι → ℝ × (D → ℝ)}

/-! ## Levels along a trajectory -/

/-- The levels of the pools over time when the individuals follow the trajectory `x`. -/
noncomputable def levelsAlong (rule : PoolRule S P D) (x : Time → ι → ℝ × (D → ℝ)) :
    Time → P → ℝ :=
  rule fun u => E.censusFrom (x u) u

/-- Along a trajectory, the level of a pool is the one reached at any earlier time, relaxed
    since. -/
theorem levelsAlong_eq_relaxation {s t : Time} (hs : t₀ ≤ s) (hst : s ≤ t)
    (h : lp.HasRates κ (fun u => E.censusFrom (x u) u) q t₀ t) :
    E.levelsAlong (lp.rule κ t₀ R₀) x t q =
      relaxation (fun u => lp.gain (κ u) (E.censusFrom (x u) u) q)
        (fun u => lp.loss (κ u) (E.censusFrom (x u) u) q) s
        (E.levelsAlong (lp.rule κ t₀ R₀) x s q) t :=
  LinearPools.rule_eq_relaxation hs hst h

/-- A sum over the individuals alive along a trajectory in which everyone survives as its program
    says. -/
theorem SurvivesAs.sum_map_censusFrom {E : Ecosystem S G K P D ι} (hx : E.SurvivesAs base x)
    (g : S → (D → ℝ) → ℝ) (t : Time) :
    ((E.censusFrom (x t) t).map fun o => o.2.1 * g o.1 o.2.2).sum =
      ∑ j ∈ E.bornBy t, E.aliveIn base t j * g (E j).species (x t j).2 := by
  rw [E.sum_map_censusFrom t (fun j => by rw [hx]; exact E.aliveIn_nonneg base t j)
    fun _ _ => zero_mul _]
  exact Finset.sum_congr rfl fun j _ => by rw [hx]

/-- Along two trajectories, the rates of change of a pool at the same levels `R` differ by the
    differences between the impacts of those alive. -/
theorem gain_sub_loss_sub {E : Ecosystem S G K P D ι} (hx : E.SurvivesAs base x)
    (hy : E.SurvivesAs base y) (k : K → ℝ) (R : P → ℝ) (t : Time) :
    lp.gain k (E.censusFrom (x t) t) q - lp.gain k (E.censusFrom (y t) t) q -
        (lp.loss k (E.censusFrom (x t) t) q - lp.loss k (E.censusFrom (y t) t) q) * R q =
      ∑ j ∈ E.bornBy t, E.aliveIn base t j *
        (lp.dynamics.impact R k (E j).species (x t j).2 q -
          lp.dynamics.impact R k (E j).species (y t j).2 q) := by
  simp only [LinearPools.gain, LinearPools.loss]
  rw [hx.sum_map_censusFrom fun s z => lp.release k s z q,
    hy.sum_map_censusFrom fun s z => lp.release k s z q,
    hx.sum_map_censusFrom fun s z => lp.uptake k s z q,
    hy.sum_map_censusFrom fun s z => lp.uptake k s z q,
    add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    simp only [LinearPools.dynamics]
    ring

/-! ## The gain of a loop -/

/-- **A loop through a pool, with a gain of at most `r`.** The trajectories `x` and `y` are two
    courses of the ecosystem from time `t₀` to `T`, in which everyone survives as its program says
    and the pools follow their equations from the levels `R₀` and `R₀'`. The individuals respond to
    the pool `q` after a delay `δ`, and change it. A difference between the levels changes what the
    pool loses by itself in proportion to its loss rate, and what those alive do to it, a delay
    later, by at most the fraction `r` of that. -/
structure PoolLoop (base : ι → LifeHistoryProgram S G K P D) (lp : LinearPools S K P D)
    (κ : Time → K → ℝ) (q : P) (δ : ℝ) (t₀ T : Time) (R₀ R₀' : Time → P → ℝ)
    (x y : Time → ι → ℝ × (D → ℝ)) (r : ℝ) : Prop where
  /-- Everyone survives as its program says along the first trajectory. -/
  survives_left : E.SurvivesAs base x
  /-- Everyone survives as its program says along the second trajectory. -/
  survives_right : E.SurvivesAs base y
  /-- The gains and the losses of the pool can be accumulated along the first trajectory. -/
  rates_left : lp.HasRates κ (fun u => E.censusFrom (x u) u) q t₀ T
  /-- The gains and the losses of the pool can be accumulated along the second trajectory. -/
  rates_right : lp.HasRates κ (fun u => E.censusFrom (y u) u) q t₀ T
  /-- The impacts of those alive respond by at most the fraction `r` of the loss rate. -/
  gain_le : ∀ u, t₀ < u → u ≤ T →
    ∑ j ∈ E.bornBy u, E.aliveIn base u j *
        |lp.dynamics.impact (E.levelsAlong (lp.rule κ t₀ R₀') y u) (κ u) (E j).species (x u j).2 q -
          lp.dynamics.impact (E.levelsAlong (lp.rule κ t₀ R₀') y u) (κ u) (E j).species
            (y u j).2 q| ≤
      r * lp.loss (κ u) (E.censusFrom (x u) u) q *
        |E.levelsAlong (lp.rule κ t₀ R₀) x (u - δ) q -
          E.levelsAlong (lp.rule κ t₀ R₀') y (u - δ) q|

variable {E} {r : ℝ}

/-- One stretch of time: when the levels differ by at most `M` at time `s`, and did when the
    individuals responded, the difference goes from `M` to `r M` at the loss rate. -/
private theorem PoolLoop.abs_sub_le_step (h : E.PoolLoop base lp κ q δ t₀ T R₀ R₀' x y r)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) {l : ℝ} (hl : 0 ≤ l)
    (hloss : ∀ u, t₀ < u → u ≤ T → l ≤ lp.loss (κ u) (E.censusFrom (x u) u) q) {s t M : ℝ}
    (hs : t₀ ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hMs : |E.levelsAlong (lp.rule κ t₀ R₀) x s q - E.levelsAlong (lp.rule κ t₀ R₀') y s q| ≤ M)
    (hM : ∀ v, s < v → v ≤ t → |E.levelsAlong (lp.rule κ t₀ R₀) x (v - δ) q -
      E.levelsAlong (lp.rule κ t₀ R₀') y (v - δ) q| ≤ M) :
    |E.levelsAlong (lp.rule κ t₀ R₀) x t q - E.levelsAlong (lp.rule κ t₀ R₀') y t q| ≤
      (r + (1 - r) * Real.exp (-l * (t - s))) * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hMs
  have hx := h.rates_left.mono hs hst ht
  have hy := h.rates_right.mono hs hst ht
  rw [E.levelsAlong_eq_relaxation hs hst (h.rates_left.mono le_rfl (hs.trans hst) ht),
    E.levelsAlong_eq_relaxation hs hst (h.rates_right.mono le_rfl (hs.trans hst) ht)]
  refine (abs_relaxation_sub_le_of_mul_loss (c := r * M) hst hx.1 hy.1 hx.2 hy.2 hMs
    fun u h₁ h₂ => ?_).trans ?_
  · have hu := hs.trans_lt h₁
    have huT := h₂.trans ht
    rw [← E.levelsAlong_eq_relaxation hs h₁.le (h.rates_right.mono le_rfl hu.le huT),
      gain_sub_loss_sub h.survives_left h.survives_right]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul, abs_of_nonneg (E.aliveIn_nonneg base u _)]
    refine (h.gain_le u hu huT).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM u h₁ h₂) hr)
      (hl.trans (hloss u hu huT))
  · have hint : l * (t - s) ≤ ∫ u in s..t, lp.loss (κ u) (E.censusFrom (x u) u) q := by
      have hconst : ∫ _ in s..t, l = l * (t - s) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [← hconst]
      exact intervalIntegral.integral_mono_on_of_le_Ioo hst intervalIntegrable_const hx.2
        fun u hu => hloss u (hs.trans_lt hu.1) (hu.2.le.trans ht)
    have hexp : Real.exp (-∫ u in s..t, lp.loss (κ u) (E.censusFrom (x u) u) q) ≤
        Real.exp (-l * (t - s)) := Real.exp_le_exp.mpr (by linarith)
    have := mul_le_mul_of_nonneg_left hexp (mul_nonneg (sub_nonneg.mpr hr1) hM0)
    linarith

/-- **Loops through a pool.** When the gain of the loop is at most `r ≤ 1` and the pool loses at
    least the fraction `l` of itself per unit of time, a difference in the levels never grows, and
    over every stretch of time `δ + L` it is multiplied by at most `r + (1 - r) e^{-l L}`. -/
theorem PoolLoop.abs_sub_le (h : E.PoolLoop base lp κ q δ t₀ T R₀ R₀' x y r) (hδ : 0 < δ)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) {l L M : ℝ} (hl : 0 ≤ l)
    (hloss : ∀ u, t₀ < u → u ≤ T → l ≤ lp.loss (κ u) (E.censusFrom (x u) u) q) (hL : 0 ≤ L)
    (hM : ∀ t, t₀ - δ < t → t ≤ t₀ → |R₀ t q - R₀' t q| ≤ M) :
    ∀ n : ℕ, ∀ t, t₀ + n * (δ + L) ≤ t → t ≤ T →
      |E.levelsAlong (lp.rule κ t₀ R₀) x t q - E.levelsAlong (lp.rule κ t₀ R₀') y t q| ≤
        (r + (1 - r) * Real.exp (-l * L)) ^ n * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM t₀ (by linarith) le_rfl)
  have hpast : ∀ t, t₀ - δ < t → t ≤ t₀ → |E.levelsAlong (lp.rule κ t₀ R₀) x t q -
      E.levelsAlong (lp.rule κ t₀ R₀') y t q| ≤ M := fun t h₁ h₂ => by
    simp only [levelsAlong, lp.rule_of_le κ t₀ _ _ h₂]
    exact hM t h₁ h₂
  have hfactor : ∀ {a : ℝ}, 0 ≤ a → r + (1 - r) * Real.exp (-l * a) ≤ 1 := fun {a} ha => by
    have : Real.exp (-l * a) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [sub_nonneg.mpr hr1]
  -- The difference never grows.
  have hle : ∀ t, t₀ - δ < t → t ≤ T → ∀ v, t₀ - δ < v → v ≤ t →
      |E.levelsAlong (lp.rule κ t₀ R₀) x v q - E.levelsAlong (lp.rule κ t₀ R₀') y v q| ≤ M := by
    refine forall_of_delay_step hδ (fun t _ h₂ v h₃ h₄ => hpast v h₃ (h₄.trans h₂))
      fun t h₁ h₂ ih v h₃ h₄ => ?_
    rcases le_or_gt v t₀ with hv | hv
    · exact hpast v h₃ hv
    · refine (h.abs_sub_le_step hr hr1 hl hloss le_rfl hv.le (h₄.trans h₂)
        (hpast t₀ (by linarith) le_rfl)
        fun w h₅ h₆ => ih (w - δ) (by linarith) (by linarith)).trans ?_
      exact mul_le_of_le_one_left hM0 (hfactor (sub_nonneg.mpr hv.le))
  intro n
  induction n with
  | zero =>
    intro t h₁ h₂
    simp only [Nat.cast_zero, zero_mul, add_zero] at h₁
    rw [pow_zero, one_mul]
    exact hle t (by linarith) h₂ t (by linarith) le_rfl
  | succ n ih =>
    intro t h₁ h₂
    push_cast at h₁
    have hn : (0 : ℝ) ≤ n * (δ + L) := by positivity
    refine (h.abs_sub_le_step hr hr1 hl hloss (s := t₀ + n * (δ + L) + δ) (by linarith)
      (by linarith) h₂ (ih _ (by linarith) (by linarith))
      fun v h₃ h₄ => ih (v - δ) (by linarith) (by linarith)).trans ?_
    have hρ : 0 ≤ r + (1 - r) * Real.exp (-l * L) :=
      add_nonneg hr (mul_nonneg (sub_nonneg.mpr hr1) (Real.exp_pos _).le)
    rw [pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg hρ n) hM0)
    have hexp : Real.exp (-l * (t - (t₀ + n * (δ + L) + δ))) ≤ Real.exp (-l * L) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have := mul_le_mul_of_nonneg_left hexp (sub_nonneg.mpr hr1)
    linarith

/-- **A loop that is weaker than the pool's own return is forgotten.** When the gain of the loop is
    less than `1` and the pool loses at least the fraction `l > 0` of itself per unit of time, any
    difference between the levels vanishes. -/
theorem tendsto_levelsAlong_sub
    (h : ∀ T, t₀ ≤ T → E.PoolLoop base lp κ q δ t₀ T R₀ R₀' x y r) (hδ : 0 < δ) (hr : 0 ≤ r)
    (hr1 : r < 1) {l M : ℝ} (hl : 0 < l)
    (hloss : ∀ u, t₀ < u → l ≤ lp.loss (κ u) (E.censusFrom (x u) u) q)
    (hM : ∀ t, t₀ - δ < t → t ≤ t₀ → |R₀ t q - R₀' t q| ≤ M) :
    Tendsto (fun t => |E.levelsAlong (lp.rule κ t₀ R₀) x t q -
      E.levelsAlong (lp.rule κ t₀ R₀') y t q|) atTop (𝓝 0) := by
  have hexp : Real.exp (-l * 1) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hfactor : r + (1 - r) * Real.exp (-l * 1) < 1 := by
    nlinarith [mul_pos (sub_pos.mpr hr1) (sub_pos.mpr hexp)]
  exact tendsto_dist_of_le_pow (x := fun t => E.levelsAlong (lp.rule κ t₀ R₀) x t q)
    (y := fun t => E.levelsAlong (lp.rule κ t₀ R₀') y t q) (τ := δ + 1) (by linarith)
    (add_nonneg hr (mul_nonneg (sub_nonneg.mpr hr1.le) (Real.exp_pos _).le)) hfactor
    fun n t ht => (h t ((le_add_of_nonneg_right (by positivity)).trans ht)).abs_sub_le hδ hr hr1.le
      hl.le (fun u hu _ => hloss u hu) zero_le_one hM n t ht le_rfl

/-- **Those who take from a pool speed its return.** When a difference between the levels changes
    the impact of each individual, a delay later, by at most the fraction `r` of what the
    individual takes of that difference, the gain of the loop is at most `r`, whatever the number
    of individuals, their species, their genomes and their lives: each one that strengthens the
    loop adds as much to the losses of the pool. -/
theorem poolLoop_of_uptake (hx : E.SurvivesAs base x) (hy : E.SurvivesAs base y)
    (hxr : lp.HasRates κ (fun u => E.censusFrom (x u) u) q t₀ T)
    (hyr : lp.HasRates κ (fun u => E.censusFrom (y u) u) q t₀ T) (hr : 0 ≤ r)
    (hdecay : ∀ u, t₀ < u → u ≤ T → 0 ≤ lp.decay (κ u) q)
    (huptake : ∀ u, t₀ < u → u ≤ T → ∀ j ∈ E.bornBy u,
      |lp.dynamics.impact (E.levelsAlong (lp.rule κ t₀ R₀') y u) (κ u) (E j).species (x u j).2 q -
          lp.dynamics.impact (E.levelsAlong (lp.rule κ t₀ R₀') y u) (κ u) (E j).species
            (y u j).2 q| ≤
        r * lp.uptake (κ u) (E j).species (x u j).2 q *
          |E.levelsAlong (lp.rule κ t₀ R₀) x (u - δ) q -
            E.levelsAlong (lp.rule κ t₀ R₀') y (u - δ) q|) :
    E.PoolLoop base lp κ q δ t₀ T R₀ R₀' x y r := by
  refine ⟨hx, hy, hxr, hyr, fun u h₁ h₂ => ?_⟩
  set d := |E.levelsAlong (lp.rule κ t₀ R₀) x (u - δ) q -
    E.levelsAlong (lp.rule κ t₀ R₀') y (u - δ) q|
  have hloss : lp.loss (κ u) (E.censusFrom (x u) u) q = lp.decay (κ u) q +
      ∑ j ∈ E.bornBy u, E.aliveIn base u j * lp.uptake (κ u) (E j).species (x u j).2 q := by
    rw [LinearPools.loss, hx.sum_map_censusFrom fun s z => lp.uptake (κ u) s z q]
  calc _ ≤ ∑ j ∈ E.bornBy u, E.aliveIn base u j *
        (r * lp.uptake (κ u) (E j).species (x u j).2 q * d) :=
      Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (huptake u h₁ h₂ j hj) (E.aliveIn_nonneg base u j)
    _ = r * (∑ j ∈ E.bornBy u, E.aliveIn base u j *
        lp.uptake (κ u) (E j).species (x u j).2 q) * d := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ r * lp.loss (κ u) (E.censusFrom (x u) u) q * d := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hr) (abs_nonneg _)
      rw [hloss]
      exact le_add_of_nonneg_left (hdecay u h₁ h₂)

end Ecosystem

/-! ## Traits that follow the level of a pool -/

namespace LifeHistoryProgram

/-- Development in which the traits follow, with delay `δ`, the level of the pool `q`, through a
    norm of reaction `f` read from the genome and the drivers drawn. Survival and reproduction are
    those of `base`. -/
noncomputable def responseToPool (base : LifeHistoryProgram S G K P D)
    (f : (s : S) → G s → (K → ℝ) → ℝ → D → ℝ) (q : P) (δ : ℝ) : LifeHistoryProgram S G K P D :=
  fun s g σ => { base s g σ with
    traits := fun a => f s g (σ (a - δ)).drivers ((σ (a - δ)).pools q) }

/-- Responding to a pool with a delay responds with that delay, when the rest of development
    does. -/
theorem respondsWithDelay_responseToPool {base : LifeHistoryProgram S G K P D} {δ : ℝ}
    (hbase : base.RespondsWithDelay δ) (f : (s : S) → G s → (K → ℝ) → ℝ → D → ℝ) (q : P) :
    (base.responseToPool f q δ).RespondsWithDelay δ := by
  intro s g σ σ' a hσ
  obtain ⟨hs, -, hr⟩ := hbase s g σ σ' a hσ
  refine ⟨hs, ?_, hr⟩
  simp only [responseToPool, hσ (a - δ) le_rfl]

/-- Drawing the lives of individuals that respond to a pool draws the lives of `base`. -/
theorem realize_responseToPool (base : LifeHistoryProgram S G K P D)
    (f : (s : S) → G s → (K → ℝ) → ℝ → D → ℝ) (q : P) (δ : ℝ) (ω : Chance → Draw) :
    (base.responseToPool f q δ).realize ω = (base.realize ω).responseToPool f q δ :=
  rfl

end LifeHistoryProgram

namespace Ecosystem

variable {E : Ecosystem S G K P D ι} {base : ι → LifeHistoryProgram S G K P D}
  {lp : LinearPools S K P D} {κ : Time → K → ℝ} {q : P} {δ : ℝ} {t₀ T : Time}
  {R₀ R₀' : Time → P → ℝ} {x y : Time → ι → ℝ × (D → ℝ)}
  {f : (s : S) → G s → (K → ℝ) → ℝ → D → ℝ} {r : ℝ}

/-- Responding to a pool leaves survival fixed. -/
theorem HasFixedSurvival.responseToPool {rule : PoolRule S P D}
    (h : E.HasFixedSurvival base rule) :
    E.HasFixedSurvival (fun i => (base i).responseToPool f q δ) rule :=
  h

variable (E) in
/-- **Traits that follow a pool.** The traits that development over time gives when they respond to
    the pool `q`. -/
theorem develop_responseToPool_snd (base : ι → LifeHistoryProgram S G K P D)
    (f : (s : S) → G s → (K → ℝ) → ℝ → D → ℝ) (q : P) (δ : ℝ) (rule : PoolRule S P D)
    (x : Time → ι → ℝ × (D → ℝ)) (t : Time) (i : ι) :
    (E.develop (fun i => (base i).responseToPool f q δ) rule x t i).2 =
      f (E i).species (E i).genome (E.driversOf i (t - δ)) (E.levelsAlong rule x (t - δ) q) := by
  have htime : (E i).birth + (t - (E i).birth - δ) = t - δ := by ring
  simp only [develop, lifeAlong, LifeHistoryProgram.responseToPool, htime]
  rfl

/-- After the initial time, the traits of a trajectory follow the level of the pool. -/
theorem Continues.snd_eq {rule : PoolRule S P D}
    (hx : E.Continues (fun i => (base i).responseToPool f q δ) rule t₀ x) {t : Time} (ht : t₀ < t)
    (i : ι) : (x t i).2 = f (E i).species (E i).genome (E.driversOf i (t - δ))
      (E.levelsAlong rule x (t - δ) q) := by
  rw [← E.develop_responseToPool_snd base f q δ rule x t i, hx.develops t ht]

/-- The traits forget what the pool forgets: those of an individual that responds with sensitivity
    `c` differ by at most `c` times the difference between the levels a delay before. -/
theorem dist_snd_le [Fintype D] {rule rule' : PoolRule S P D}
    (hx : E.Continues (fun i => (base i).responseToPool f q δ) rule t₀ x)
    (hy : E.Continues (fun i => (base i).responseToPool f q δ) rule' t₀ y) {i : ι} {c : ℝ}
    (hc : ∀ u R R', dist (f (E i).species (E i).genome (E.driversOf i u) R)
      (f (E i).species (E i).genome (E.driversOf i u) R') ≤ c * |R - R'|) {t : Time} (ht : t₀ < t) :
    dist (x t i).2 (y t i).2 ≤
      c * |E.levelsAlong rule x (t - δ) q - E.levelsAlong rule' y (t - δ) q| := by
  rw [hx.snd_eq ht, hy.snd_eq ht]
  exact hc _ _ _

variable (E) in
/-- What the individuals do to the pool `q` when their traits follow a level can be accumulated from
    time `t₀` to `T`, whatever the level, as long as it is measurable and bounded. The supply, the
    decay, the releases and the uptakes only have to be bounded and measurable over time. -/
structure HasPoolRates (lp : LinearPools S K P D) (κ : Time → K → ℝ)
    (f : (s : S) → G s → (K → ℝ) → ℝ → D → ℝ) (q : P) (δ : ℝ) (t₀ T : Time) : Prop where
  /-- The supply can be accumulated. -/
  inflow : IntervalIntegrable (fun u => lp.inflow (κ u) q) volume t₀ T
  /-- The decay can be accumulated. -/
  decay : IntervalIntegrable (fun u => lp.decay (κ u) q) volume t₀ T
  /-- What each individual releases can be accumulated, whatever level `L` its traits follow. -/
  release : ∀ (L : Time → ℝ) (B : ℝ), Measurable L → (∀ u, |L u| ≤ B) → ∀ j,
    IntervalIntegrable (fun u => lp.release (κ u) (E j).species
      (f (E j).species (E j).genome (E.driversOf j (u - δ)) (L u)) q) volume t₀ T
  /-- What each individual takes can be accumulated, whatever level `L` its traits follow. -/
  uptake : ∀ (L : Time → ℝ) (B : ℝ), Measurable L → (∀ u, |L u| ≤ B) → ∀ j,
    IntervalIntegrable (fun u => lp.uptake (κ u) (E j).species
      (f (E j).species (E j).genome (E.driversOf j (u - δ)) (L u)) q) volume t₀ T

/-- **The pool equations can be solved along every trajectory**: when the rates can be accumulated
    whatever the level, they can along the trajectory that the individuals and the pool produce
    together, from any measurable and bounded history of the level. -/
theorem Continues.hasRates (hδ : 0 < δ) (hrates : E.HasPoolRates lp κ f q δ t₀ T)
    (hx : E.Continues (fun i => (base i).responseToPool f q δ) (lp.rule κ t₀ R₀) t₀ x)
    (hR₀ : Measurable fun t => R₀ t q) {B : ℝ} (hB : ∀ t ≤ t₀, |R₀ t q| ≤ B) (ht₀ : t₀ ≤ T) :
    lp.HasRates κ (fun u => E.censusFrom (x u) u) q t₀ T := by
  -- What is accumulated by individuals who are alive can be accumulated.
  have hsum : ∀ {s : Time}, t₀ ≤ s → ∀ {F : ι → Time → ℝ},
      (∀ j, IntervalIntegrable (F j) volume t₀ s) →
      IntervalIntegrable (fun u => ∑ j ∈ E.bornBy u, E.aliveIn base u j * F j u) volume t₀ s :=
    fun hs F hF => (E.withLives (fun i => base i (E i).species (E i).genome (E.abioticByAge i))
      E.pools).intervalIntegrable_expectedTotal hs hF
  have hxa : E.SurvivesAs base x := hx.survives
  have key : ∀ n : ℕ, ∀ s, t₀ ≤ s → s ≤ T → s ≤ t₀ + n * δ →
      lp.HasRates κ (fun u => E.censusFrom (x u) u) q t₀ s := by
    intro n
    induction n with
    | zero =>
      intro s h₁ _ h₃
      obtain rfl : s = t₀ := le_antisymm (by simpa using h₃) h₁
      exact ⟨IntervalIntegrable.refl, IntervalIntegrable.refl⟩
    | succ n ih =>
      intro s h₁ h₂ h₃
      push_cast at h₃
      have hn : (0 : ℝ) ≤ n * δ := by positivity
      have hs' : t₀ ≤ max t₀ (s - δ) := le_max_left _ _
      have hr := ih (max t₀ (s - δ)) hs' (max_le ht₀ (by linarith)) (max_le (by linarith)
        (by linarith))
      -- Up to a delay before `s`, the level is continuous, hence measurable and bounded.
      set R := relaxation (fun u => lp.gain (κ u) (E.censusFrom (x u) u) q)
        (fun u => lp.loss (κ u) (E.censusFrom (x u) u) q) t₀ (R₀ t₀ q) with hR
      have hcont : ContinuousOn R (Set.Icc t₀ (max t₀ (s - δ))) := by
        rw [← Set.uIcc_of_le hs']
        exact (absolutelyContinuous_relaxation hr.1 hr.2).continuousOn
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
      set p : Time → Time := fun u => max t₀ (min (u - δ) (max t₀ (s - δ))) with hp
      have hpmem : ∀ u, p u ∈ Set.Icc t₀ (max t₀ (s - δ)) := fun u =>
        ⟨le_max_left _ _, max_le hs' (min_le_right _ _)⟩
      set L : Time → ℝ := fun u => if u - δ ≤ t₀ then R₀ (u - δ) q else R (p u) with hL
      have hLm : Measurable L := by
        refine Measurable.ite (measurableSet_le (measurable_id.sub_const δ) measurable_const)
          (hR₀.comp (measurable_id.sub_const δ)) ?_
        exact (hcont.comp_continuous (by fun_prop) hpmem).measurable
      have hLB : ∀ u, |L u| ≤ max B C := fun u => by
        by_cases h : u - δ ≤ t₀
        · simp only [hL, ite_eq_left h]
          exact (hB _ h).trans (le_max_left _ _)
        · simp only [hL, ite_eq_right h]
          exact (hC _ (hpmem u)).trans (le_max_right _ _)
      -- The individuals follow it until `s`.
      have hlevel : ∀ u, t₀ < u → u ≤ s →
          E.levelsAlong (lp.rule κ t₀ R₀) x (u - δ) q = L u := fun u _ hu => by
        by_cases h : u - δ ≤ t₀
        · simp only [hL, ite_eq_left h, levelsAlong, lp.rule_of_le κ t₀ R₀ _ h]
        · have hpu : p u = u - δ := by
            rw [hp]
            simp only
            rw [min_eq_left ((sub_le_sub_right hu δ).trans (le_max_right _ _)),
              max_eq_right (not_le.mp h).le]
          simp only [hL, ite_eq_right h, levelsAlong, hpu,
            lp.rule_of_ge κ t₀ R₀ _ (not_le.mp h).le, hR]
      have hsub : Set.uIcc t₀ s ⊆ Set.uIcc t₀ T := by
        rw [Set.uIcc_of_le h₁, Set.uIcc_of_le ht₀]
        exact Set.Icc_subset_Icc le_rfl h₂
      have htraits : ∀ u ∈ Set.uIoc t₀ s, ∀ j, f (E j).species (E j).genome
          (E.driversOf j (u - δ)) (L u) = (x u j).2 := fun u hu j => by
        rw [Set.uIoc_of_le h₁] at hu
        rw [hx.snd_eq hu.1, hlevel u hu.1 hu.2]
      constructor
      · refine ((hrates.inflow.mono_set hsub).add (hsum h₁ fun j =>
          (hrates.release L _ hLm hLB j).mono_set hsub)).congr fun u hu => ?_
        simp only [LinearPools.gain]
        rw [hxa.sum_map_censusFrom fun s z => lp.release (κ u) s z q]
        simp only [htraits u hu]
      · refine ((hrates.decay.mono_set hsub).add (hsum h₁ fun j =>
          (hrates.uptake L _ hLm hLB j).mono_set hsub)).congr fun u hu => ?_
        simp only [LinearPools.loss]
        rw [hxa.sum_map_censusFrom fun s z => lp.uptake (κ u) s z q]
        simp only [htraits u hu]
  obtain ⟨n, hn⟩ := exists_nat_ge ((T - t₀) / δ)
  exact key n T ht₀ le_rfl (by have := (div_le_iff₀ hδ).mp hn; linarith)

/-- **The sensitivities through a pool.** Take two trajectories whose pools have the same history,
    and whose traits differ by at most `w j` from time `t₀` to `t - δ`. The traits that development
    gives at time `t` differ by at most `∑ j, poolSensitivity c (k / l) i j * w j`: individual `j`
    changes the traits of `i` by its impact on the pool, times the sensitivity of `i`, over the
    time `1 / l` that the pool remembers. -/
theorem dist_develop_responseToPool_le [Fintype D] (hx : E.SurvivesAs base x)
    (hy : E.SurvivesAs base y) {t : Time}
    (hxr : lp.HasRates κ (fun u => E.censusFrom (x u) u) q t₀ (t - δ))
    (hyr : lp.HasRates κ (fun u => E.censusFrom (y u) u) q t₀ (t - δ)) {l : ℝ} (hl : 0 < l)
    (hloss : ∀ u, t₀ < u → u ≤ t - δ → l ≤ lp.loss (κ u) (E.censusFrom (x u) u) q)
    {c k w : ι → ℝ} (hc0 : ∀ i, 0 ≤ c i) (hk0 : ∀ j, 0 ≤ k j) (hw0 : ∀ j, 0 ≤ w j)
    (hc : ∀ i u R R', dist (f (E i).species (E i).genome (E.driversOf i u) R)
      (f (E i).species (E i).genome (E.driversOf i u) R') ≤ c i * |R - R'|)
    (hk : ∀ u, t₀ < u → u ≤ t - δ → ∀ j ∈ E.bornBy u, ∀ z z',
      |lp.dynamics.impact (E.levelsAlong (lp.rule κ t₀ R₀) y u) (κ u) (E j).species z q -
          lp.dynamics.impact (E.levelsAlong (lp.rule κ t₀ R₀) y u) (κ u) (E j).species z' q| ≤
        k j * dist z z')
    (hw : ∀ u, t₀ < u → u ≤ t - δ → ∀ j ∈ E.bornBy u, dist (x u j).2 (y u j).2 ≤ w j) (i : ι) :
    dist (E.develop (fun i => (base i).responseToPool f q δ) (lp.rule κ t₀ R₀) x t i).2
        (E.develop (fun i => (base i).responseToPool f q δ) (lp.rule κ t₀ R₀) y t i).2 ≤
      ∑ j ∈ E.bornBy (t - δ), poolSensitivity c (fun j => k j / l) i j * w j := by
  have hsum : ∑ j ∈ E.bornBy (t - δ), poolSensitivity c (fun j => k j / l) i j * w j =
      c i * ((∑ j ∈ E.bornBy (t - δ), k j * w j) / l) := by
    rw [Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [poolSensitivity]
      ring
  have hC : 0 ≤ ∑ j ∈ E.bornBy (t - δ), k j * w j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hk0 j) (hw0 j)
  rw [hsum, E.develop_responseToPool_snd, E.develop_responseToPool_snd]
  refine (hc i _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (hc0 i))
  rcases le_total (t - δ) t₀ with ht | ht
  · simp only [levelsAlong, lp.rule_of_le κ t₀ R₀ _ ht, sub_self, abs_zero]
    exact div_nonneg hC hl.le
  rw [E.levelsAlong_eq_relaxation le_rfl ht hxr, E.levelsAlong_eq_relaxation le_rfl ht hyr]
  refine (abs_relaxation_sub_le (c := ∑ j ∈ E.bornBy (t - δ), k j * w j) ht hl hxr.1 hyr.1 hxr.2
    hyr.2 hloss fun u h₁ h₂ => ?_).trans ?_
  · rw [← E.levelsAlong_eq_relaxation le_rfl h₁.le (hyr.mono le_rfl h₁.le h₂),
      gain_sub_loss_sub hx hy]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (E.bornBy_mono h₂)
        fun j _ _ => mul_nonneg (hk0 j) (hw0 j)))
    rw [abs_mul, abs_of_nonneg (E.aliveIn_nonneg base u j)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (E.aliveIn_le_one base u j)).trans ?_
    exact (hk u h₁ h₂ j hj _ _).trans (mul_le_mul_of_nonneg_left (hw u h₁ h₂ j hj) (hk0 j))
  · simp only [levelsAlong, lp.rule_of_le κ t₀ R₀ _ le_rfl, sub_self, abs_zero, mul_zero, zero_add]
    refine mul_le_of_le_one_right (div_nonneg hC hl.le) ?_
    linarith [Real.exp_pos (-l * (t - δ - t₀))]

/-- **Pools sum impacts.** When the traits of individual `j` respond to the level with sensitivity
    `c j`, and its impact on the pool to its traits with sensitivity `k u j` at time `u`, the gain
    of the loop is at most `r` as soon as the products `k u j * c j` of those alive add up to at
    most `r` times the loss rate: the eigenvalue of `poolSensitivity`, relative to the losses. -/
theorem poolLoop_of_sensitivity [Fintype D]
    (hx : E.Continues (fun i => (base i).responseToPool f q δ) (lp.rule κ t₀ R₀) t₀ x)
    (hy : E.Continues (fun i => (base i).responseToPool f q δ) (lp.rule κ t₀ R₀') t₀ y)
    (hxr : lp.HasRates κ (fun u => E.censusFrom (x u) u) q t₀ T)
    (hyr : lp.HasRates κ (fun u => E.censusFrom (y u) u) q t₀ T)
    {c : ι → ℝ} {k : Time → ι → ℝ} (hk0 : ∀ u j, 0 ≤ k u j)
    (hc : ∀ j u R R', dist (f (E j).species (E j).genome (E.driversOf j u) R)
      (f (E j).species (E j).genome (E.driversOf j u) R') ≤ c j * |R - R'|)
    (hk : ∀ u, t₀ < u → u ≤ T → ∀ j ∈ E.bornBy u, ∀ z z',
      |lp.dynamics.impact (E.levelsAlong (lp.rule κ t₀ R₀') y u) (κ u) (E j).species z q -
          lp.dynamics.impact (E.levelsAlong (lp.rule κ t₀ R₀') y u) (κ u) (E j).species z' q| ≤
        k u j * dist z z')
    (hr : ∀ u, t₀ < u → u ≤ T → ∑ j ∈ E.bornBy u, poolSensitivity c (k u) j j * E.aliveIn base u j ≤
      r * lp.loss (κ u) (E.censusFrom (x u) u) q) :
    E.PoolLoop base lp κ q δ t₀ T R₀ R₀' x y r := by
  refine ⟨hx.survives, hy.survives, hxr, hyr, fun u h₁ h₂ => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hr u h₁ h₂) (abs_nonneg _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have h := (hk u h₁ h₂ j hj (x u j).2 (y u j).2).trans
    (mul_le_mul_of_nonneg_left (dist_snd_le hx hy (hc j) h₁) (hk0 u j))
  refine (mul_le_mul_of_nonneg_left h (E.aliveIn_nonneg base u j)).trans (le_of_eq ?_)
  simp only [poolSensitivity]
  ring

end Ecosystem
