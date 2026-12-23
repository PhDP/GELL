module

public import GELL.Ecology.Generations

@[expose] public section

/-!
# Annual organisms

Ecosystems that generate their births (`Genesis`), in which generations do not overlap. Everyone
lives for one unit of time and breeds once (`Genesis.IsAnnual`). Generation `n` is born at time `n`
(`Genesis.IsAnnual.birth_eq`), those alive in the middle of year `n` are its members
(`Genesis.IsAnnual.history_ne_none_iff`), and the next generation is counted by their broods
(`Genesis.IsAnnual.card_names_succ`). Nobody gives the number of individuals: it follows, in every
outcome of the draws, from what individuals do. `GELL.Ecology.Births.Regulation` asks which
individuals keep it in bounds, and `GELL.Ecology.Births.Sexes` what becomes of it when they need a
mate.
-/

open MeasureTheory

/-- The life of an annual organism: it lives for one unit of time and breeds once, by mode `m` at
    age `a`, with `N` offspring. -/
noncomputable def LifeHistory.annual {D : Type*} (m : Mode) (a : Age) (ha : 0 < a) (N : ℕ)
    (z : Age → D → ℝ) : LifeHistory D :=
  ⟨Survival.step 1, Reproduction.semelparous m a ha (PMF.pure N) (summable_clutch_pure N), z⟩

/-- An annual organism that breeds at age `1` at the latest has the brood that it was expected to
    have, whatever the draws. -/
theorem LifeHistory.broodSize_annual {D : Type*} (o : Chance → Draw) {m : Mode} {a : Age}
    (ha : 0 < a) (h1 : a ≤ 1) (N : ℕ) (z : Age → D → ℝ) (m' : Mode) (n : ℕ) :
    (LifeHistory.annual m a ha N z).broodSize o m' n = if m' = m ∧ n = 0 then N else 0 := by
  have hs : Survival.step 1 a = 1 := by
    rw [Survival.step_apply]
    exact ite_eq_left (.inr (by exact_mod_cast h1))
  rw [LifeHistory.annual, LifeHistory.broodSize_semelparous, hs]
  simp only [(o .death).2.2, and_true]

/-- An annual organism does not reproduce before the age at which it breeds. -/
theorem LifeHistory.events_annual_Iic {D : Type*} (m : Mode) {a b : Age} (ha : 0 < a) (hb : b < a)
    (N : ℕ) (z : Age → D → ℝ) (m' : Mode) :
    (LifeHistory.annual m a ha N z).reproduction.events m' (Set.Iic b) = 0 := by
  rw [LifeHistory.annual, Reproduction.events_semelparous]
  split_ifs
  · rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_notMem (by simpa using hb)]
  · rfl

namespace Genesis

/-! ## Annual organisms -/

section Annual

variable {S Γ K P D F : Type*} {G : S → Type*} [Fintype Γ]

/-- Everyone is annual: founders are born at time `0`, and whatever the environment, everyone lives
    for one unit of time and breeds once, at the end of its life if it bears its offspring. -/
structure IsAnnual (g : Genesis S G Γ K P D F) : Prop where
  /-- Founders are born together. -/
  founding : ∀ f, g.founding f = 0
  /-- Every genome develops an annual life in any environment. -/
  life : ∀ s γ σ, ∃ m a ha N z, g.dev s γ σ = LifeHistory.annual m a ha N z ∧ a ≤ 1 ∧
    (m ≠ .sired → a = 1)

variable {g : Genesis S G Γ K P D F} {ω : Lineage F → Chance → Draw} {x : Time → Roster G D F}

/-- Generation `n` of annual organisms is born at time `n`. -/
theorem IsAnnual.birth_eq (hg : g.IsAnnual) {i : Lineage F} {b : Newborn G F}
    (h : g.newborn ω x i = some b) : b.birth = i.generation := by
  induction i generalizing b with
  | founder f =>
    rw [← Option.some.inj h]
    simp [hg.founding, Lineage.generation]
  | offspring p m n k ih =>
    obtain ⟨b', hb', ho⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hk, hbirth, -⟩ := offspring_eq_some_iff.mp ho
    obtain ⟨m', a, ha, N, z, hlife, h1, hend⟩ :=
      hg.life b'.genotype.1 b'.genotype.2 fun a => g.environment x p (b'.birth + a)
    replace hlife : (g.individual x p b').lifeHistory = LifeHistory.annual m' a ha N z := hlife
    rw [hlife, LifeHistory.broodSize_annual _ ha h1] at hk
    split_ifs at hk with hc
    · have ha1 : a = 1 := hend fun hm => by
        have := (of_offspring_eq_some ho).2
        rw [hc.1, hm] at this
        exact absurd this (by decide)
      rw [hbirth, eventTime, hlife, LifeHistory.annual, Reproduction.eventAge_semelparous,
        ite_eq_left hc, EReal.toReal_coe, ih hb', ha1, Lineage.generation]
      push_cast
      ring
    · exact absurd hk (Nat.not_lt_zero k)

/-- Those alive in the middle of year `n` are the members of generation `n`. -/
theorem IsAnnual.history_ne_none_iff (hg : g.IsAnnual) (n : ℕ) (i : Lineage F) :
    g.history ω (n + 1 / 2) i ≠ none ↔
      (g.newborn ω (g.history ω) i).isSome ∧ i.generation = n := by
  rw [Option.ne_none_iff_exists']
  have halive : ∀ b, g.newborn ω (g.history ω) i = some b →
      (0 < ((g.individual (g.history ω) i b).realize (ω i)).aliveProb (n + 1 / 2) ↔
        i.generation = n) := fun b hb => by
    obtain ⟨m, a, ha, N, z, hlife, -⟩ :=
      hg.life b.genotype.1 b.genotype.2 fun a => g.environment (g.history ω) i (b.birth + a)
    have hreal : ((g.individual (g.history ω) i b).realize (ω i)).aliveProb (n + 1 / 2) =
        (Survival.step 1).alive (n + 1 / 2 - b.birth) := by
      change ((g.dev _ _ _).realize (ω i)).survival.alive (n + 1 / 2 - b.birth) = _
      rw [hlife]
      exact congrArg (fun l : LifeHistory D => l.survival.alive (n + 1 / 2 - b.birth))
        (LifeHistory.realize_semelparous (ω i) 1 ha N z)
    rw [hreal, hg.birth_eq hb, Survival.alive_step_of_nonneg zero_le_one]
    constructor
    · intro h
      split_ifs at h with hc
      · have h₁ : (i.generation : ℝ) < n + 1 := by linarith [hc.1]
        have h₂ : (n + 1 / 2 - i.generation : ℝ) ≤ 1 := by exact_mod_cast hc.2
        have h₃ : (n : ℝ) < i.generation + 1 := by linarith
        have h₁' : i.generation < n + 1 := by exact_mod_cast h₁
        have h₃' : n < i.generation + 1 := by exact_mod_cast h₃
        omega
      · exact absurd h (lt_irrefl _)
    · rintro rfl
      have hhalf : ((1 / 2 : ℝ) : EReal) ≤ 1 := by exact_mod_cast (by norm_num : (1 / 2 : ℝ) ≤ 1)
      rw [add_sub_cancel_left, ite_eq_left ⟨by norm_num, hhalf⟩]
      exact one_pos
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨b, hb, h, -⟩ := history_eq_some_iff.mp hv
    exact ⟨by rw [hb]; rfl, (halive b hb).mp h⟩
  · rintro ⟨hs, hn⟩
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨_, history_eq_some_iff.mpr ⟨b, hb, (halive b hb).mpr hn, rfl⟩⟩

/-- The names of those alive in the middle of year `n` are those of generation `n`. -/
theorem IsAnnual.mem_names_iff (hg : g.IsAnnual) {n : ℕ} {i : Lineage F} :
    i ∈ (g.history ω (n + 1 / 2)).names ↔
      (g.newborn ω (g.history ω) i).isSome ∧ i.generation = n :=
  (Roster.mem_names (g.finite_history ω _)).trans (hg.history_ne_none_iff n i)

open Classical in
/-- The members of generation `n` that are born with some property are as many as those with this
    property that are alive in the middle of year `n`. -/
theorem IsAnnual.encard_generation (hg : g.IsAnnual) (n : ℕ) (Q : Newborn G F → Prop) :
    {i : g.Born ω | i.name.generation = n ∧ Q i.newborn}.encard =
      ((g.history ω (n + 1 / 2)).names.filter fun i =>
        ∃ b, g.newborn ω (g.history ω) i = some b ∧ Q b).card := by
  rw [← Born.name_injective.encard_image, ← Set.encard_coe_eq_coe_finsetCard]
  congr 1
  ext i
  rw [Finset.mem_coe, Finset.mem_filter, hg.mem_names_iff]
  constructor
  · rintro ⟨j, ⟨hj, hQ⟩, rfl⟩
    exact ⟨⟨j.2, hj⟩, j.newborn, j.newborn_eq, hQ⟩
  · rintro ⟨⟨-, hi⟩, b, hb, hQ⟩
    exact ⟨.mk hb, ⟨hi, by rwa [Born.newborn_mk]⟩, rfl⟩

/-- Generation `n` has as many members as there are individuals alive in the middle of year `n`. -/
theorem IsAnnual.generationSize_eq (hg : g.IsAnnual) (n : ℕ) :
    g.generationSize ω n = (g.history ω (n + 1 / 2)).names.card := by
  classical
  have h := hg.encard_generation (ω := ω) n fun _ => True
  simp only [and_true] at h
  rw [generationSize, h, Finset.filter_true_of_mem fun i hi =>
    Option.isSome_iff_exists.mp (hg.mem_names_iff.mp hi).1]

/-- The first generation is that of the founders. -/
theorem IsAnnual.names_zero (hg : g.IsAnnual) [Fintype F] [DecidableEq (Lineage F)] :
    (g.history ω ((0 : ℕ) + 1 / 2)).names = Finset.univ.image Lineage.founder := by
  ext i
  rw [hg.mem_names_iff, Finset.mem_image]
  constructor
  · rintro ⟨-, hi⟩
    cases i with
    | founder f => exact ⟨f, Finset.mem_univ f, rfl⟩
    | offspring p m n k => simp [Lineage.generation] at hi
  · rintro ⟨f, -, rfl⟩
    exact ⟨rfl, rfl⟩

open Classical in
/-- **A generation is counted by the broods of the one before.** When each member `p` of generation
    `n` has `brood p` offspring, all from its only event of mode `mode p`, the next generation has
    the sum of these broods as its number of members. The same holds for the lineages with a
    property `Q` that they keep, such as those of a founder or of a clone. -/
theorem IsAnnual.card_filter_names_succ (hg : g.IsAnnual) {n : ℕ} (mode : Lineage F → Mode)
    (brood : Lineage F → ℕ)
    (h : ∀ p ∈ (g.history ω (n + 1 / 2)).names, ∀ m l k,
      (g.newborn ω (g.history ω) (.offspring p m l k)).isSome ↔
        m = mode p ∧ l = 0 ∧ k < brood p)
    {Q : Lineage F → Prop} (hQ : ∀ p m l k, Q (.offspring p m l k) ↔ Q p) :
    ((g.history ω ((n + 1 : ℕ) + 1 / 2)).names.filter Q).card =
      ∑ p ∈ (g.history ω (n + 1 / 2)).names.filter Q, brood p := by
  have hsucc : (g.history ω ((n + 1 : ℕ) + 1 / 2)).names.filter Q =
      (((g.history ω (n + 1 / 2)).names.filter Q).sigma fun p => Finset.range (brood p)).image
        fun pk => .offspring pk.1 (mode pk.1) 0 pk.2 := by
    ext i
    rw [Finset.mem_filter, hg.mem_names_iff, Finset.mem_image]
    constructor
    · rintro ⟨⟨hs, hi⟩, hq⟩
      cases i with
      | founder f => simp [Lineage.generation] at hi
      | offspring p m l k =>
        have hp : p ∈ (g.history ω (n + 1 / 2)).names := hg.mem_names_iff.mpr ⟨by
          obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
          obtain ⟨b, hb, -⟩ := Option.bind_eq_some_iff.mp hc
          rw [hb]
          rfl, by simpa [Lineage.generation] using hi⟩
        obtain ⟨rfl, rfl, hk⟩ := (h p hp m l k).mp hs
        exact ⟨⟨p, k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hp, (hQ _ _ _ _).mp hq⟩,
          Finset.mem_range.mpr hk⟩, rfl⟩
    · rintro ⟨⟨p, k⟩, hpk, rfl⟩
      obtain ⟨hp, hk⟩ := Finset.mem_sigma.mp hpk
      obtain ⟨hp, hq⟩ := Finset.mem_filter.mp hp
      exact ⟨⟨(h p hp _ _ _).mpr ⟨rfl, rfl, Finset.mem_range.mp hk⟩, by
        simp [Lineage.generation, (hg.mem_names_iff.mp hp).2]⟩, (hQ _ _ _ _).mpr hq⟩
  rw [hsucc, Finset.card_image_of_injective _ fun a b hab => by cases a; cases b; cases hab; rfl,
    Finset.card_sigma]
  simp only [Finset.card_range]

/-- The members of a generation are as many as the broods of the one before add up to. -/
theorem IsAnnual.card_names_succ (hg : g.IsAnnual) {n : ℕ} (mode : Lineage F → Mode)
    (brood : Lineage F → ℕ)
    (h : ∀ p ∈ (g.history ω (n + 1 / 2)).names, ∀ m l k,
      (g.newborn ω (g.history ω) (.offspring p m l k)).isSome ↔
        m = mode p ∧ l = 0 ∧ k < brood p) :
    (g.history ω ((n + 1 : ℕ) + 1 / 2)).names.card =
      ∑ p ∈ (g.history ω (n + 1 / 2)).names, brood p := by
  simpa using hg.card_filter_names_succ mode brood h (Q := fun _ => True) fun _ _ _ _ => Iff.rfl

end Annual

end Genesis
