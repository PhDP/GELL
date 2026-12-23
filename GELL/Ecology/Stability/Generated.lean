module

public import GELL.Ecology.Births
public import GELL.Ecology.Stability.Native

@[expose] public section

/-!
# Stability while individuals are born and die

The stability results of `GELL.Ecology.Stability.Native` hold in the ecosystems that generate their
own births (`GELL.Ecology.Births`). There, chance has been drawn: at any time an individual is
alive or it is not, and only those alive count. The conditions are read at each time, on the
individuals alive at that time, so they do not require a fixed set of individuals, nor a bound on
how many will ever be born.

A generated ecosystem continues its own history (`Genesis.continues_perceived`). When the traits of
its individuals are perturbed up to some time, it forgets the perturbation as long as the
sensitivities of those alive contract (`Genesis.eventually_dist_le_of_contracts`). When individuals
respond to the mean of the others, a sensitivity below `1` is enough, however many are born
(`Genesis.eventually_dist_le_toMean`): the newborns respond to a crowd in which each of them counts
for less.

The two histories have the same births. What different traits would do to the births, and so to the
number of individuals, is not followed here.
-/

open Filter Topology

namespace Genesis

variable {S Γ K P D F : Type*} {G : S → Type*} [Fintype Γ]
  (g : Genesis S G Γ K P D F) (ω : Lineage F → Chance → Draw)
  {base : LifeHistoryProgram S G K P D}

/-- When survival follows the drivers, the survival drawn for each individual does too. -/
theorem hasFixedSurvival (hbase : base.SurvivalFollowsDrivers) :
    (g.ecosystem ω).HasFixedSurvival (fun i => base.realize (ω i.name)) g.rule :=
  Ecosystem.hasFixedSurvival_of_followsDrivers _
    (fun i : g.Born ω => hbase.realize (ω i.name)) g.rule

variable [Fintype D] {R : ResponseRule S G K D} {δ : ℝ}

/-- **A generated ecosystem continues its own history**, from any time, when its individuals respond
    to the others by the rule `R` and their survival follows the drivers. -/
theorem continues_perceived (hdev : g.dev = base.responseToOthers R δ)
    (hbase : base.SurvivalFollowsDrivers) (t₀ : Time) :
    (g.ecosystem ω).Continues (fun i => (base.realize (ω i.name)).responseToOthers R δ) g.rule t₀
      (g.ecosystem ω).perceived := by
  refine Ecosystem.continues_perceived _ (g.hasFixedSurvival ω hbase).responseToOthers ?_
    (g.followsRule_ecosystem ω) t₀
  have h := g.isRealizedDeveloped_ecosystem ω
  rw [hdev] at h
  exact h

variable [Nonempty D]

/-- **A generated ecosystem forgets perturbations**, while its individuals are born and die, when
    the sensitivities of those alive contract at a rate `r < 1` from time `t₀` on. The trajectory
    `y` is what development makes of a perturbed history of the traits. From some time on, its
    traits are as close as wanted to those of the ecosystem, for everyone alive. -/
theorem eventually_dist_le_of_contracts (hdev : g.dev = base.responseToOthers R δ)
    (hbase : base.SurvivalFollowsDrivers) (hpartner : ∀ s s', 0 ≤ R.partner s s') {m : ℝ}
    (hm : ∀ d, ∑ d', |R.channel d d'| ≤ m) (hδ : 0 < δ) {v : g.Born ω → ℝ} (hv0 : ∀ i, 0 ≤ v i)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) {t₀ : Time}
    (hv : ∀ t, t₀ - δ < t →
      (g.ecosystem ω).Contracts (fun i => base.realize (ω i.name)) R m δ v r t)
    {y : Time → g.Born ω → ℝ × (D → ℝ)}
    (hy : (g.ecosystem ω).Continues (fun i => (base.realize (ω i.name)).responseToOthers R δ)
      g.rule t₀ y) {B : ℝ} (hB : 0 ≤ B)
    (hpast : ∀ t, t₀ - δ ≤ t → t ≤ t₀ → ∀ i ∈ (g.ecosystem ω).present t,
      dist ((g.ecosystem ω).perceived t i) (y t i) ≤ B * v i) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ i ∈ (g.ecosystem ω).present t,
      dist ((g.ecosystem ω).perceived t i) (y t i) ≤ ε * v i := by
  have hx := g.continues_perceived ω hdev hbase t₀
  -- Being present is being alive as the program says.
  have halive : ∀ t i, i ∈ (g.ecosystem ω).present t ↔
      0 < (g.ecosystem ω).aliveIn (fun i => base.realize (ω i.name)) t i := fun t i => by
    have hs : ((g.ecosystem ω) i).aliveProb t =
        (g.ecosystem ω).aliveIn (fun i => base.realize (ω i.name)) t i := hx.survives t i
    rw [Community.mem_present, hs]
  have h := (g.ecosystem ω).eventually_dist_le_of_contracts (g.hasFixedSurvival ω hbase) hpartner
    hm hδ hv0 hr hr1 hv hx hy hB (fun t h₁ h₂ i hi => hpast t h₁ h₂ i ((halive t i).mpr hi)) hε
  exact h.mono fun t ht i hi => ht i ((halive t i).mp hi)

/-- **However many are born.** In a generated ecosystem whose individuals respond to the mean of the
    others alive, with a sensitivity `|κ|` that times the channels is at most `r < 1`, perturbations
    of the traits are forgotten, whatever the number of individuals, their births and their
    deaths. -/
theorem eventually_dist_le_toMean {own : (s : S) → G s → (K → ℝ) → D → ℝ}
    {κ : (s : S) → G s → (K → ℝ) → ℝ} {Ψ : Matrix D D ℝ}
    (hdev : g.dev = base.responseToOthers (.toMean own κ Ψ) δ)
    (hbase : base.SurvivalFollowsDrivers) {m : ℝ} (hm : ∀ d, ∑ d', |Ψ d d'| ≤ m) (hδ : 0 < δ)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hκ : ∀ s γ k, |κ s γ k| * m ≤ r) {t₀ : Time}
    {y : Time → g.Born ω → ℝ × (D → ℝ)}
    (hy : (g.ecosystem ω).Continues
      (fun i => (base.realize (ω i.name)).responseToOthers (.toMean own κ Ψ) δ) g.rule t₀ y)
    {B : ℝ} (hB : 0 ≤ B)
    (hpast : ∀ t, t₀ - δ ≤ t → t ≤ t₀ → ∀ i ∈ (g.ecosystem ω).present t,
      dist ((g.ecosystem ω).perceived t i) (y t i) ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ i ∈ (g.ecosystem ω).present t,
      dist ((g.ecosystem ω).perceived t i) (y t i) ≤ ε := by
  have h := g.eventually_dist_le_of_contracts ω (v := fun _ => 1) hdev hbase
    (fun _ _ => zero_le_one) hm hδ (fun _ => zero_le_one) hr hr1
    (fun t _ => (g.ecosystem ω).contracts_toMean hr fun i => hκ _ _ _) hy hB
    (fun t h₁ h₂ i hi => by rw [mul_one]; exact hpast t h₁ h₂ i hi) hε
  simpa only [mul_one] using h

end Genesis
