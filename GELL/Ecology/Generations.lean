module

public import GELL.Ecology.Births
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.Independence.Basic

@[expose] public section

/-!
# Generations

How many individuals does an ecosystem generate? When the individuals do not affect each other,
the generated births (`GELL.Ecology.Births`) are a branching process, and their numbers can be
computed from the life history alone. Take a clone whose genotype develops the same life history `l`
whatever its environment (`Genesis.IsClone`), and let `R` be the offspring that an individual is
expected to leave over its life (`LifeHistory.lifetimeOffspring`). Over fair draws:
* the mean number of individuals of generation `n` is `R ^ n` for each founder
  (`Genesis.IsClone.lintegral_generationSize`): the generated births agree, on average, with the
  expected ones, at every generation;
* the mean number of individuals ever born is `(1 - R)⁻¹` for each founder
  (`Genesis.IsClone.lintegral_card_born`), so that when `R < 1` finitely many are born, almost
  surely (`Genesis.IsClone.ae_finite_born`): the clone goes extinct, as Watson and Galton (1875)
  found for family names.

For a clone, `R` is the lifetime reproduction of the Euler–Lotka equation
(`LifeHistory.lifetimeReproduction_of_clonal`), so that the clones that go extinct for sure are
those whose growth rate is negative (`LifeHistory.IsGrowthRate.nonneg_iff`).

A life history can also leave nothing to chance. When every individual breeds once, with `N`
offspring exactly, generation `n` has `N ^ n` individuals for each founder in every outcome of the
draws, not only on average (`Genesis.generationSize_semelparous`): a mass of `1` in the events is
one event.

## References

* Watson, H. W. & Galton, F. (1875). On the probability of the extinction of families. *J.
  Anthropol. Inst.* 4, 138–144.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {S Γ K P D F : Type*} {G : S → Type*} [Fintype Γ]

/-! ## Everyone, one generation after the other -/

namespace Lineage

/-- The founders, and the offspring of each individual, one for each mode, event and rank, are
    everyone. -/
def equiv : F ⊕ (Lineage F × Mode × ℕ × ℕ) ≃ Lineage F where
  toFun
    | .inl f => .founder f
    | .inr (p, m, n, k) => .offspring p m n k
  invFun
    | .founder f => .inl f
    | .offspring p m n k => .inr (p, m, n, k)
  left_inv s := by rcases s with f | ⟨p, m, n, k⟩ <;> rfl
  right_inv i := by cases i <;> rfl

/-- The founder of a lineage, and the births that lead from it to an individual. -/
def path : Lineage F → F × List (Mode × ℕ × ℕ)
  | .founder f => (f, [])
  | .offspring p m n k => (p.path.1, (m, n, k) :: p.path.2)

/-- With countably many founders, names are countably many. -/
instance [Countable F] : Countable (Lineage F) := by
  refine Function.Injective.countable (f := path) fun i j h => ?_
  induction i generalizing j with
  | founder f =>
    cases j with
    | founder f' => exact congrArg _ (Prod.mk.inj h).1
    | offspring => simp [path] at h
  | offspring p m n k ih =>
    cases j with
    | founder => simp [path] at h
    | offspring p' m' n' k' =>
      simp only [path, Prod.mk.injEq, List.cons.injEq] at h
      obtain ⟨h₁, ⟨rfl, rfl, rfl⟩, h₂⟩ := h
      rw [ih _ (Prod.ext h₁ h₂)]

/-- Who is born, with the draws `ω`, when everyone has the life history `l`: the founders, and the
    offspring of the individuals born. -/
def IsBorn (l : LifeHistory D) (ω : Lineage F → Chance → Draw) : Lineage F → Prop
  | .founder _ => True
  | .offspring p m n k => p.IsBorn l ω ∧ k < l.broodSize (ω p) m n

end Lineage

namespace Genesis

variable (g : Genesis S G Γ K P D F)

include g in
/-- Founders are countably many, since finitely many are born by any time. -/
theorem countable_founders : Countable F := by
  have hcover : (Set.univ : Set F) = ⋃ n : ℕ, {f | g.founding f ≤ n} := by
    ext f
    simpa using exists_nat_ge (g.founding f)
  rw [← Set.countable_univ_iff, hcover]
  exact Set.countable_iUnion fun n => (g.finite_founders n).countable

/-- The number of individuals of generation `n` that are ever born, in the outcome `ω` of the
    draws. -/
noncomputable def generationSize (ω : Lineage F → Chance → Draw) (n : ℕ) : ℕ∞ :=
  {i : g.Born ω | i.name.generation = n}.encard

/-- The number of individuals of species `s` in generation `n` that are ever born, in the outcome
    `ω` of the draws. -/
noncomputable def speciesSize (ω : Lineage F → Chance → Draw) (n : ℕ) (s : S) : ℕ∞ :=
  {i : g.Born ω | i.name.generation = n ∧ i.newborn.genotype.1 = s}.encard

/-! ## Clones whose individuals do not affect each other -/

/-- The founders are a clone of genotype `γ`, which develops the life history `l` in any environment
    and reproduces by cloning only. -/
structure IsClone (γ : Sigma G) (l : LifeHistory D) : Prop where
  /-- Every founder has the genotype `γ`. -/
  founder : ∀ f, g.founder f = γ
  /-- The genotype develops the same life history in any environment. -/
  develops : ∀ σ, g.dev γ.1 γ.2 σ = l
  /-- Cloning is open to the genotype. -/
  clonal : .clonal ∈ g.sys.modes γ
  /-- It is the only mode that it uses. -/
  usesOnly : l.reproduction.UsesOnly {.clonal}

namespace IsClone

variable {g} {γ : Sigma G} {l : LifeHistory D} (h : g.IsClone γ l)

include h

private theorem newborn_iff (ω : Lineage F → Chance → Draw) (x : Time → Roster G D F)
    (i : Lineage F) : (∀ b, g.newborn ω x i = some b → b.genotype = γ) ∧
      ((g.newborn ω x i).isSome ↔ i.IsBorn l ω) := by
  induction i with
  | founder f =>
    exact ⟨fun b hb => by rw [← Option.some.inj hb]; exact h.founder f, iff_of_true rfl trivial⟩
  | offspring p m n k ih =>
    rcases hp : g.newborn ω x p with _ | b
    · have hnone : g.newborn ω x (.offspring p m n k) = none := by simp [newborn, hp]
      have hnot : ¬ p.IsBorn l ω := by simpa [hp] using ih.2
      rw [hnone]
      exact ⟨fun b hb => (Option.some_ne_none b hb.symm).elim,
        iff_of_false (by simp) fun hc => hnot hc.1⟩
    · have hb : b.genotype = γ := ih.1 b hp
      have hborn : p.IsBorn l ω := by simpa [hp] using ih.2
      have hl : (g.individual x p b).lifeHistory = l := by
        change g.dev b.genotype.1 b.genotype.2 _ = l
        rw [hb]
        exact h.develops _
      have hnew : g.newborn ω x (.offspring p m n k) = g.offspring ω x p b m n k := by
        simp [newborn, hp]
      -- There are no broods by the other modes.
      have hmode : k < l.broodSize (ω p) m n → m = .clonal := fun hk => by
        by_contra hm
        rw [l.broodSize_eq_zero (ω p) (h.usesOnly m (by simpa using hm))] at hk
        exact absurd hk (Nat.not_lt_zero k)
      rw [hnew]
      constructor
      · intro c hc
        obtain ⟨hk, -, γ', -, hz⟩ := offspring_eq_some_iff.mp hc
        rw [hl] at hk
        rw [hmode hk] at hz
        exact (Option.some.inj hz).symm.trans hb
      · rw [Option.isSome_iff_exists]
        constructor
        · rintro ⟨c, hc⟩
          obtain ⟨hk, -⟩ := offspring_eq_some_iff.mp hc
          exact ⟨hborn, hl ▸ hk⟩
        · rintro ⟨-, hk⟩
          obtain rfl := hmode hk
          refine ⟨⟨b.genotype, g.eventTime ω x p b .clonal n, .alone ⟨.clonal, by decide⟩ p n k⟩,
            offspring_eq_some_iff.mpr ⟨hl.symm ▸ hk, rfl, b.genotype,
              conception_eq_some_iff.mpr (.inl ⟨by decide, hb ▸ h.clonal, rfl, rfl⟩), rfl⟩⟩

/-- In a clone whose individuals do not affect each other, everyone has the same genotype. -/
theorem genotype_eq {ω : Lineage F → Chance → Draw} (i : g.Born ω) : i.newborn.genotype = γ :=
  (h.newborn_iff ω _ i.name).1 _ i.newborn_eq

/-- Who is born in a clone whose individuals do not affect each other depends on the life histories
    only. -/
theorem isSome_newborn_iff (ω : Lineage F → Chance → Draw) (i : Lineage F) :
    (g.newborn ω (g.history ω) i).isSome ↔ i.IsBorn l ω :=
  (h.newborn_iff ω _ i).2

open Classical in
private theorem generationSize_eq_tsum (ω : Lineage F → Chance → Draw) (n : ℕ) :
    (g.generationSize ω n : ℝ≥0∞) =
      ∑' i : Lineage F, if i.generation = n ∧ i.IsBorn l ω then 1 else 0 := by
  have himage : Born.name '' {i : g.Born ω | i.name.generation = n} =
      {i : Lineage F | i.generation = n ∧ i.IsBorn l ω} := by
    ext i
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hj, (h.isSome_newborn_iff ω _).mp j.2⟩
    · rintro ⟨hn, hi⟩
      exact ⟨⟨i, (h.isSome_newborn_iff ω i).mpr hi⟩, hn, rfl⟩
  rw [generationSize, ← Born.name_injective.encard_image, himage, ← ENNReal.tsum_set_one,
    tsum_subtype _ fun _ => (1 : ℝ≥0∞)]
  exact tsum_congr fun i => by simp [Set.indicator_apply]

end IsClone

end Genesis

/-! ## The draws of an individual are independent of those of its ancestors -/

section Independence

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Pr : Measure Ω} {X : Lineage F × Chance → Ω → Draw}

/-- What the draws of the individuals `A` tell. -/
@[instance_reducible] private def told (X : Lineage F × Chance → Ω → Draw)
    (A : Set (Lineage F)) : MeasurableSpace Ω :=
  ⨆ c ∈ {c : Lineage F × Chance | c.1 ∈ A}, MeasurableSpace.comap (X c) inferInstance

omit mΩ in
private theorem told_mono {A B : Set (Lineage F)} (hAB : A ⊆ B) : told X A ≤ told X B :=
  biSup_mono fun _ hc => hAB hc

omit mΩ in
private theorem measurable_told {A : Set (Lineage F)} {a : Lineage F} (ha : a ∈ A) (c : Chance) :
    Measurable[told X A] (X (a, c)) :=
  measurable_iff_comap_le.mpr (le_iSup₂_of_le (a, c) ha le_rfl)

omit mΩ in
/-- The size of a brood is told by the draws of its parent. -/
private theorem measurableSet_brood (l : LifeHistory D) {A : Set (Lineage F)} {p : Lineage F}
    (hp : p ∈ A) (m : Mode) (n k : ℕ) :
    MeasurableSet[told X A] {o | k < l.broodSize (fun c => X (p, c) o) m n} := by
  let _ := told X A
  exact l.measurable_broodSize (X := fun c => X (p, c)) (fun c => measurable_told hp c) m n
    measurableSet_Ioi

omit mΩ in
/-- Whether an individual is born is told by the draws of the previous generations. -/
private theorem measurableSet_isBorn (l : LifeHistory D) (i : Lineage F) :
    MeasurableSet[told X {a | a.generation < i.generation}]
      {o | i.IsBorn l fun a c => X (a, c) o} := by
  induction i with
  | founder f =>
    have : {o | (Lineage.founder f).IsBorn l fun a c => X (a, c) o} = Set.univ :=
      Set.eq_univ_of_forall fun _ => trivial
    rw [this]
    exact MeasurableSet.univ
  | offspring p m n k ih =>
    change MeasurableSet[told X {a | a.generation < p.generation + 1}]
      ({o | p.IsBorn l fun a c => X (a, c) o} ∩ {o | k < l.broodSize (fun c => X (p, c) o) m n})
    have hsub : {a : Lineage F | a.generation < p.generation} ⊆
        {a | a.generation < p.generation + 1} := fun _ ha => Nat.lt_succ_of_lt ha
    exact MeasurableSet.inter (told_mono hsub _ ih)
      (measurableSet_brood l (Nat.lt_succ_self p.generation) m n k)

/-- Whether an individual is born is measurable in the outcome. -/
private theorem measurableSet_isBorn' (hX : IsFair X Pr) (l : LifeHistory D) (i : Lineage F) :
    MeasurableSet {o | i.IsBorn l fun a c => X (a, c) o} :=
  iSup₂_le (fun c _ => (hX.uniform c).measurable.comap_le) _ (measurableSet_isBorn l i)

/-- **Births multiply.** The probability that an offspring is born is that its parent is, times that
    its parent has that offspring: the life of the parent is independent of the lives that led to
    its birth. -/
private theorem measure_isBorn_offspring (hX : IsFair X Pr) (l : LifeHistory D) (p : Lineage F)
    (m : Mode) (n k : ℕ) :
    Pr {o | (Lineage.offspring p m n k).IsBorn l fun a c => X (a, c) o} =
      Pr {o | p.IsBorn l fun a c => X (a, c) o} *
        Pr {o | k < l.broodSize (fun c => X (p, c) o) m n} := by
  have hle : ∀ c, MeasurableSpace.comap (X c) inferInstance ≤ mΩ := fun c =>
    (hX.uniform c).measurable.comap_le
  have hind := indep_iSup_of_disjoint (S := {c : Lineage F × Chance |
    c.1 ∈ {a : Lineage F | a.generation < p.generation}})
    (T := {c : Lineage F × Chance | c.1 ∈ ({p} : Set (Lineage F))}) hle hX.indep.iIndep
    (Set.disjoint_left.mpr fun c hc hc' => by
      have h₁ : c.1.generation < p.generation := hc
      have h₂ : c.1 = p := hc'
      rw [h₂] at h₁
      exact lt_irrefl _ h₁)
  exact (Indep_iff _ _ _).mp hind _ _ (measurableSet_isBorn l p)
    (measurableSet_brood l (Set.mem_singleton p) m n k)

end Independence

/-! ## The mean number of individuals -/

namespace Genesis.IsClone

variable {g : Genesis S G Γ K P D F} {γ : Sigma G} {l : LifeHistory D} (h : g.IsClone γ l)
variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {X : Lineage F × Chance → Ω → Draw}

open Classical in
/-- The expected offspring of an individual, one by one: the probabilities that it has each of
    them add up to its lifetime offspring. -/
private theorem tsum_measure_brood (hX : IsFair X Pr) (l : LifeHistory D) (p : Lineage F) :
    ∑' s : Mode × ℕ × ℕ, Pr {o | s.2.2 < l.broodSize (fun c => X (p, c) o) s.1 s.2.1} =
      l.lifetimeOffspring := by
  have hm : ∀ m n, Measurable fun o => l.broodSize (fun c => X (p, c) o) m n := fun m n =>
    l.measurable_broodSize (fun c => (hX.uniform (p, c)).measurable) m n
  -- A number is the number of ranks below it.
  have hone : ∀ m n, ∑' k, Pr {o | k < l.broodSize (fun c => X (p, c) o) m n} =
      ∫⁻ o, (l.broodSize (fun c => X (p, c) o) m n : ℝ≥0∞) ∂Pr := fun m n => by
    have hset : ∀ k, MeasurableSet {o | k < l.broodSize (fun c => X (p, c) o) m n} := fun k =>
      hm m n measurableSet_Ioi
    calc ∑' k, Pr {o | k < l.broodSize (fun c => X (p, c) o) m n}
        = ∑' k, ∫⁻ o, {o | k < l.broodSize (fun c => X (p, c) o) m n}.indicator 1 o ∂Pr :=
          tsum_congr fun k => (lintegral_indicator_one (hset k)).symm
      _ = ∫⁻ o, ∑' k, {o | k < l.broodSize (fun c => X (p, c) o) m n}.indicator 1 o ∂Pr :=
          (lintegral_tsum fun k => (measurable_one.indicator (hset k)).aemeasurable).symm
      _ = _ := lintegral_congr fun o => by
          rw [tsum_eq_sum (s := Finset.range (l.broodSize (fun c => X (p, c) o) m n))]
          · rw [Finset.sum_congr rfl fun k hk =>
              Set.indicator_of_mem (Finset.mem_range.mp hk) (1 : Ω → ℝ≥0∞)]
            simp
          · exact fun k hk => Set.indicator_of_notMem (fun hc => hk (Finset.mem_range.mpr hc)) _
  rw [tsum_prod', tsum_fintype, LifeHistory.lifetimeOffspring]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [tsum_prod', ← l.tsum_lintegral_broodSize (hX.individual p) m]
  exact tsum_congr fun n => hone m n

open Classical in
/-- The mean number of individuals of generation `n`, one by one. -/
private theorem tsum_measure_isBorn (hX : IsFair X Pr) (l : LifeHistory D) (n : ℕ) :
    ∑' i : Lineage F, (if i.generation = n then Pr {o | i.IsBorn l fun a c => X (a, c) o} else 0) =
      ENat.card F * l.lifetimeOffspring ^ n := by
  have hP : IsProbabilityMeasure Pr := hX.indep.isProbabilityMeasure
  induction n with
  | zero =>
    rw [← Lineage.equiv.tsum_eq, CompleteLattice.summable.tsum_sum CompleteLattice.summable]
    simp [Lineage.equiv, Lineage.generation, Lineage.IsBorn]
  | succ n ih =>
    rw [← Lineage.equiv.tsum_eq, CompleteLattice.summable.tsum_sum CompleteLattice.summable]
    have hfounder : ∀ f : F, (if (Lineage.equiv (.inl f)).generation = n + 1 then
        Pr {o | (Lineage.equiv (.inl f)).IsBorn l fun a c => X (a, c) o} else 0) = 0 := fun f =>
      ite_eq_right (Nat.succ_ne_zero n).symm
    have hoffspring : ∀ (p : Lineage F) (s : Mode × ℕ × ℕ),
        (if (Lineage.equiv (.inr (p, s))).generation = n + 1 then
          Pr {o | (Lineage.equiv (.inr (p, s))).IsBorn l fun a c => X (a, c) o} else 0) =
        (if p.generation = n then Pr {o | p.IsBorn l fun a c => X (a, c) o} else 0) *
          Pr {o | s.2.2 < l.broodSize (fun c => X (p, c) o) s.1 s.2.1} := by
      rintro p ⟨m, n', k⟩
      change (if p.generation + 1 = n + 1 then
        Pr {o | (Lineage.offspring p m n' k).IsBorn l fun a c => X (a, c) o} else 0) = _
      by_cases hp : p.generation = n
      · rw [ite_eq_left hp, ite_eq_left (congrArg (· + 1) hp)]
        exact measure_isBorn_offspring hX l p m n' k
      · rw [ite_eq_right hp, ite_eq_right fun hc => hp (Nat.succ_injective hc), zero_mul]
    simp only [hfounder, tsum_zero, zero_add]
    rw [tsum_prod']
    simp only [hoffspring, ENNReal.tsum_mul_left, tsum_measure_brood hX l]
    rw [ENNReal.tsum_mul_right, ih, pow_succ, mul_assoc]

include h

/-- **The generated births agree with the expected ones, at every generation.** Over fair draws, the
    mean number of individuals of generation `n` is `R ^ n` for each founder, with `R` the offspring
    that an individual is expected to leave over its life. -/
theorem lintegral_generationSize (hX : IsFair X Pr) (n : ℕ) :
    ∫⁻ o, (g.generationSize (fun i c => X (i, c) o) n : ℝ≥0∞) ∂Pr =
      ENat.card F * l.lifetimeOffspring ^ n := by
  classical
  have := g.countable_founders
  simp only [h.generationSize_eq_tsum]
  have hone : ∀ i : Lineage F, (fun o => if i.generation = n ∧ i.IsBorn l fun a c => X (a, c) o
      then (1 : ℝ≥0∞) else 0) = {o | i.generation = n ∧ i.IsBorn l fun a c => X (a, c) o}.indicator
        1 := fun i => by
    funext o
    simp [Set.indicator_apply]
  have hset : ∀ i : Lineage F,
      MeasurableSet {o | i.generation = n ∧ i.IsBorn l fun a c => X (a, c) o} := fun i =>
    (MeasurableSet.const _).inter (measurableSet_isBorn' hX l i)
  rw [lintegral_tsum fun i => by
    rw [hone i]
    exact (measurable_one.indicator (hset i)).aemeasurable, ← tsum_measure_isBorn hX l n]
  refine tsum_congr fun i => ?_
  rw [hone i, lintegral_indicator_one (hset i)]
  by_cases hi : i.generation = n <;> simp [hi]

open Classical in
private theorem card_born_eq_tsum (ω : Lineage F → Chance → Draw) :
    (ENat.card (g.Born ω) : ℝ≥0∞) = ∑' i : Lineage F, if i.IsBorn l ω then 1 else 0 := by
  rw [← Set.encard_univ, ← Born.name_injective.encard_image, ← ENNReal.tsum_set_one,
    tsum_subtype _ fun _ => (1 : ℝ≥0∞)]
  refine tsum_congr fun i => ?_
  have hmem : i ∈ Born.name '' (Set.univ : Set (g.Born ω)) ↔ i.IsBorn l ω := by
    rw [← h.isSome_newborn_iff ω i]
    constructor
    · rintro ⟨j, -, rfl⟩
      exact j.2
    · exact fun hi => ⟨⟨i, hi⟩, trivial, rfl⟩
  rw [Set.indicator_apply]
  simp only [hmem]

private theorem aemeasurable_card_born (hX : IsFair X Pr) :
    AEMeasurable (fun o => (ENat.card (g.Born fun i c => X (i, c) o) : ℝ≥0∞)) Pr := by
  classical
  have := g.countable_founders
  simp only [h.card_born_eq_tsum]
  exact (Measurable.tsum fun i => Measurable.ite (measurableSet_isBorn' hX l i) measurable_const
    measurable_const).aemeasurable

/-- **The mean number of individuals ever born** is `(1 - R)⁻¹` for each founder, which is infinite
    when `R ≥ 1`. -/
theorem lintegral_card_born (hX : IsFair X Pr) :
    ∫⁻ o, (ENat.card (g.Born fun i c => X (i, c) o) : ℝ≥0∞) ∂Pr =
      ENat.card F * (1 - l.lifetimeOffspring)⁻¹ := by
  classical
  have := g.countable_founders
  -- Everyone belongs to one generation.
  have hsum : ∀ ω, (ENat.card (g.Born ω) : ℝ≥0∞) = ∑' n, (g.generationSize ω n : ℝ≥0∞) :=
    fun ω => by
      simp only [h.card_born_eq_tsum, h.generationSize_eq_tsum]
      rw [tsum_comm]
      refine tsum_congr fun i => ?_
      rw [tsum_eq_single i.generation fun n hn => ite_eq_right fun hc => hn hc.1.symm]
      simp only [true_and]
  have hm : ∀ n, Measurable fun o => (g.generationSize (fun i c => X (i, c) o) n : ℝ≥0∞) :=
    fun n => by
      simp only [h.generationSize_eq_tsum]
      exact Measurable.tsum fun i => Measurable.ite
        ((MeasurableSet.const _).inter (measurableSet_isBorn' hX l i)) measurable_const
          measurable_const
  simp only [hsum]
  rw [lintegral_tsum fun n => (hm n).aemeasurable]
  simp only [h.lintegral_generationSize hX, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-- **Extinction.** A clone whose individuals are expected to leave less than one offspring each
    dies out: almost surely, finitely many individuals are ever born. -/
theorem ae_finite_born [Finite F] (hX : IsFair X Pr) (hR : l.lifetimeOffspring < 1) :
    ∀ᵐ o ∂Pr, Finite (g.Born fun i c => X (i, c) o) := by
  have := g.countable_founders
  have hmean := h.lintegral_card_born hX
  have hfin : (ENat.card F : ℝ≥0∞) * (1 - l.lifetimeOffspring)⁻¹ ≠ ∞ := by
    refine ENNReal.mul_ne_top ?_ (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hR).ne')
    simp [ENat.card_eq_coe_natCard]
  filter_upwards [ae_lt_top' (h.aemeasurable_card_born hX) (hmean ▸ hfin)] with o ho
  rw [← ENat.card_lt_top]
  exact ENat.toENNReal_lt_top.mp ho

/-! ### Lives that leave nothing to chance -/

omit h

/-- When the life history leaves nothing to chance, so that every life drawn from it is the same,
    who is born does not depend on the draws. -/
private theorem isBorn_iff_of_certain (hl : ∀ ω, l.realize ω = l) (ω ω' : Lineage F → Chance → Draw)
    (i : Lineage F) : i.IsBorn l ω ↔ i.IsBorn l ω' := by
  have hbrood : ∀ ω₁ ω₂ m n, l.broodSize ω₁ m n = l.broodSize ω₂ m n := fun ω₁ ω₂ m n => by
    conv_lhs => rw [← hl ω₂]
    exact l.broodSize_realize ω₂ ω₁ m n
  induction i with
  | founder f => exact Iff.rfl
  | offspring p m n k ih => exact and_congr ih (by rw [hbrood (ω p) (ω' p)])

include h

/-- **Certain lives make certain numbers.** When the life history leaves nothing to chance, the
    number of individuals of generation `n` is `R ^ n` for each founder in every outcome of the
    draws, not only on average. -/
theorem generationSize_of_certain (hl : ∀ ω, l.realize ω = l) (ω : Lineage F → Chance → Draw)
    (n : ℕ) : (g.generationSize ω n : ℝ≥0∞) = ENat.card F * l.lifetimeOffspring ^ n := by
  classical
  have hX := isFair_fairDraws (Lineage F × Chance)
  rw [← h.lintegral_generationSize hX n]
  have hconst : ∀ o : Lineage F × Chance → Draw,
      (g.generationSize (fun i c => o (i, c)) n : ℝ≥0∞) = g.generationSize ω n := fun o => by
    simp only [h.generationSize_eq_tsum, isBorn_iff_of_certain hl _ ω]
  simp only [hconst, lintegral_const, measure_univ, mul_one]

end Genesis.IsClone

/-! ## A clone from any life history -/

/-- The genesis of a clone with the life history `l`, whatever `l` is as long as nobody reproduces
    before some age `α`: founders `F` born at time `0`, without drivers nor pools. -/
noncomputable def Genesis.clone (F : Type*) [Finite F] (l : LifeHistory D) {α : Age} (hα : 0 < α)
    (hl : ∀ m, l.reproduction.events m (Set.Iic α) = 0) :
    Genesis Unit (fun _ => Unit) Unit Empty Empty D F where
  sys := clonalSystem (Σ _ : Unit, Unit)
  dev _ _ _ := l
  founder _ := ⟨(), ()⟩
  founding _ := 0
  drivers _ := ⟨0, 0, fun _ => le_rfl⟩
  draw _ _ := 0
  rule := .given Unit D 0
  gestation _ := 1
  preference _ _ := 0
  delay := 1
  delay_pos := one_pos
  dev_delay _ _ _ _ _ _ := ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  rule_causal := PoolRule.isCausal_given 0
  delay_le_gestation _ := le_rfl
  maturity := α
  maturity_pos := hα
  dev_matures _ _ _ m := hl m
  finite_founders _ := Set.toFinite _

/-- The founders of `Genesis.clone` are a clone whose individuals do not affect each other, when the
    life history reproduces by cloning only. -/
theorem Genesis.isClone_clone (F : Type*) [Finite F] {l : LifeHistory D} {α : Age} (hα : 0 < α)
    (hl : ∀ m, l.reproduction.events m (Set.Iic α) = 0)
    (hclonal : l.reproduction.UsesOnly {.clonal}) :
    (Genesis.clone F l hα hl).IsClone ⟨(), ()⟩ l where
  founder _ := rfl
  develops _ := rfl
  clonal := rfl
  usesOnly := hclonal

/-- **One event is one event.** Clones that all live to age `d`, and breed once, at age `a ≤ d`,
    with `N` offspring, make generations of `N ^ n` individuals for each founder, in every outcome
    of the draws: they double at each generation when `N = 2`. -/
theorem Genesis.generationSize_semelparous (F : Type*) [Finite F] {a : Age} (ha : 0 < a) {d : EReal}
    (had : a ≤ d) (N : ℕ) (z : Age → D → ℝ) (ω : Lineage F → Chance → Draw) (n : ℕ) :
    ((Genesis.clone F ⟨Survival.step d, Reproduction.semelparous .clonal a ha (PMF.pure N)
      (summable_clutch_pure N), z⟩ (half_pos ha) fun m => by
        rw [Reproduction.events_semelparous]
        split_ifs
        · rw [Measure.dirac_apply' _ measurableSet_Iic]
          simp [half_lt_self ha]
        · rfl).generationSize ω n : ℝ≥0∞) = ENat.card F * (N : ℝ≥0∞) ^ n := by
  have hR : (⟨Survival.step d, Reproduction.semelparous .clonal a ha (PMF.pure N)
      (summable_clutch_pure N), z⟩ : LifeHistory D).lifetimeOffspring = N := by
    rw [LifeHistory.lifetimeOffspring_semelparous, Survival.step_apply, ite_eq_left (.inr had),
      clutchMean_pure, one_mul, ENNReal.ofReal_natCast]
  refine ((Genesis.isClone_clone F (half_pos ha) _ fun m hm => ?_).generationSize_of_certain
    (fun ω => LifeHistory.realize_semelparous ω d ha N z) ω n).trans (by rw [hR])
  rw [Reproduction.events_semelparous, ite_eq_right (by simpa using hm)]
