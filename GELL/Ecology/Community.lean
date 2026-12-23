module

public import GELL.Ecology.Individual

@[expose] public section

/-!
# Communities

A community is a family of individuals (`Individual`), of any number of species, and nothing else.
Time is continuous and generations overlap: individuals born at different times live together,
each at its own age, whatever its species. The family can be infinite, so that a community can last
for ever even though its members die, but only finitely many individuals are born before any given
time (`Community.finite_born`).

Species are the names that individuals carry (`Community.members`); they can also be derived from
which individuals can produce offspring together (`GELL.Ecology.Species`).

In expectation, each individual counts with the probability that it is alive
(`Individual.aliveProb`), which is `0` before its birth. All the aggregates of a community are sums
over its individuals weighted by these probabilities (`Community.expectedTotal`): abundances,
biomass, impacts on the pools. Expected births are the births that the members of a species are
expected to bear over an interval of time (`Community.expectedBirths`).

Individuals see each other through a census (`Community.others`): the species, the probability of
being alive and the traits of the individuals that may be alive. Neither the dead nor the unborn
are in it.
-/

/-- A community: a family of individuals indexed by `ι`, finitely many of them born by any time. -/
@[ext] structure Community (S : Type*) (G : S → Type*) (D : Type*) (ι : Type*) where
  /-- The individuals. -/
  individual : ι → Individual S G D
  /-- Finitely many individuals are born by any time, as in every finite family. -/
  finite_born : ∀ t, {i | (individual i).birth ≤ t}.Finite := by exact fun _ => Set.toFinite _

namespace Community

variable {S D ι : Type*} {G : S → Type*} (C : Community S G D ι)

instance : CoeFun (Community S G D ι) fun _ => ι → Individual S G D := ⟨individual⟩

/-- The individuals born by time `t`, alive or dead. -/
noncomputable def bornBy (t : Time) : Finset ι :=
  (C.finite_born t).toFinset

/-- An individual is born by time `t` when its birth is not later. -/
@[simp] theorem mem_bornBy {t : Time} {i : ι} : i ∈ C.bornBy t ↔ (C i).birth ≤ t :=
  (C.finite_born t).mem_toFinset

/-- Individuals born by a time are born by later times. -/
theorem bornBy_mono : Monotone C.bornBy := fun _ _ h _ hi =>
  C.mem_bornBy.mpr ((C.mem_bornBy.mp hi).trans h)

/-! ## Aggregates -/

/-- The expected total of `f` over the individuals alive at time `t`: each individual counts with
    the probability that it is alive. -/
noncomputable def expectedTotal (t : Time) (f : ι → ℝ) : ℝ :=
  ∑ i ∈ C.bornBy t, (C i).aliveProb t * f i

/-- Individuals not born yet add nothing to a total, so that it is the same over any set that
    holds all those born. -/
theorem expectedTotal_eq_sum_of_subset {t : Time} {A : Finset ι} (hA : C.bornBy t ⊆ A)
    (f : ι → ℝ) : C.expectedTotal t f = ∑ i ∈ A, (C i).aliveProb t * f i :=
  Finset.sum_subset hA fun i _ hi => by
    rw [(C i).aliveProb_of_lt_birth (not_le.mp (C.mem_bornBy.not.mp hi)), zero_mul]

/-- In a finite community, a total is a sum over everyone. -/
theorem expectedTotal_eq_sum [Fintype ι] (t : Time) (f : ι → ℝ) :
    C.expectedTotal t f = ∑ i, (C i).aliveProb t * f i :=
  C.expectedTotal_eq_sum_of_subset (Finset.subset_univ _) f

/-- A total depends only on the individuals that may be alive. -/
theorem expectedTotal_congr {t : Time} {f g : ι → ℝ}
    (h : ∀ i, 0 < (C i).aliveProb t → f i = g i) : C.expectedTotal t f = C.expectedTotal t g :=
  Finset.sum_congr rfl fun i _ => by
    rcases ((C i).aliveProb_nonneg t).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · rw [h i hpos]

/-- Totals keep the order. -/
theorem expectedTotal_le {t : Time} {f g : ι → ℝ} (h : ∀ i, 0 < (C i).aliveProb t → f i ≤ g i) :
    C.expectedTotal t f ≤ C.expectedTotal t g :=
  Finset.sum_le_sum fun i _ => by
    rcases ((C i).aliveProb_nonneg t).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (h i hpos) hpos.le

/-- A total of quantities that are never negative is not negative. -/
theorem expectedTotal_nonneg {t : Time} {f : ι → ℝ} (h : ∀ i, 0 < (C i).aliveProb t → 0 ≤ f i) :
    0 ≤ C.expectedTotal t f := by
  simpa [expectedTotal] using C.expectedTotal_le (f := 0) (g := f) h

/-- Totals add. -/
theorem expectedTotal_add (t : Time) (f g : ι → ℝ) :
    C.expectedTotal t (f + g) = C.expectedTotal t f + C.expectedTotal t g := by
  simp only [expectedTotal, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Totals scale. -/
theorem expectedTotal_const_mul (t : Time) (c : ℝ) (f : ι → ℝ) :
    C.expectedTotal t (fun i => c * f i) = c * C.expectedTotal t f := by
  simp only [expectedTotal, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ## Species -/

open Classical in
/-- The members of species `s` born by time `t`: the individuals that carry its name. -/
noncomputable def members (s : S) (t : Time) : Finset ι :=
  (C.bornBy t).filter fun i => (C i).species = s

/-- Membership in a species is a name and a birth. -/
@[simp] theorem mem_members {s : S} {t : Time} {i : ι} :
    i ∈ C.members s t ↔ (C i).birth ≤ t ∧ (C i).species = s := by
  simp [members]

open Classical in
/-- A total over the members of a species is a sum over those born by then, or by any later
    time. -/
theorem expectedTotal_members (s : S) {t t' : Time} (h : t ≤ t') (f : ι → ℝ) :
    C.expectedTotal t (fun i => if (C i).species = s then f i else 0) =
      ∑ i ∈ C.members s t', (C i).aliveProb t * f i := by
  rw [C.expectedTotal_eq_sum_of_subset (C.bornBy_mono h), members, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_ite, mul_zero]

open Classical in
/-- The expected abundance of species `s` at time `t`: the expected number of its members
    alive. -/
noncomputable def expectedAbundance (s : S) (t : Time) : ℝ :=
  C.expectedTotal t fun i => if (C i).species = s then 1 else 0

/-- An expected abundance sums the probabilities of being alive over the members. -/
theorem expectedAbundance_eq_sum (s : S) (t : Time) :
    C.expectedAbundance s t = ∑ i ∈ C.members s t, (C i).aliveProb t := by
  simp only [expectedAbundance, C.expectedTotal_members s le_rfl, mul_one]

/-- An expected abundance is never negative. -/
theorem expectedAbundance_nonneg (s : S) (t : Time) : 0 ≤ C.expectedAbundance s t := by
  rw [expectedAbundance_eq_sum]
  exact Finset.sum_nonneg fun i _ => (C i).aliveProb_nonneg t

/-- The expected abundance of a species is at most the number of its members born so far. -/
theorem expectedAbundance_le_card (s : S) (t : Time) :
    C.expectedAbundance s t ≤ (C.members s t).card := by
  rw [expectedAbundance_eq_sum]
  calc ∑ i ∈ C.members s t, (C i).aliveProb t ≤ ∑ _i ∈ C.members s t, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => (C i).aliveProb_le_one t
    _ = (C.members s t).card := by simp

/-- The expected number of births that the members of species `s` bear between times `t₁` and
    `t₂`, at their ages then. An outcrossed offspring counts for the parent that bears it, so that
    every birth counts once. -/
noncomputable def expectedBirths (s : S) (t₁ t₂ : Time) : ℝ :=
  ∑ i ∈ C.members s t₂, (C i).lifeHistory.birthsBetween ((C i).age t₁) ((C i).age t₂)

/-- Expected births are never negative. -/
theorem expectedBirths_nonneg (s : S) (t₁ t₂ : Time) : 0 ≤ C.expectedBirths s t₁ t₂ :=
  Finset.sum_nonneg fun _ _ => LifeHistory.birthsBetween_nonneg _ _ _

/-! ## Census -/

open Classical in
/-- The individuals present at time `t`: those that are alive with a positive probability. -/
noncomputable def present (t : Time) : Finset ι :=
  (C.bornBy t).filter fun i => 0 < (C i).aliveProb t

/-- An individual is present when it may be alive. -/
@[simp] theorem mem_present {t : Time} {i : ι} : i ∈ C.present t ↔ 0 < (C i).aliveProb t := by
  simp only [present, Finset.mem_filter, mem_bornBy, and_iff_right_iff_imp]
  exact (C i).birth_le_of_aliveProb_pos

/-- The census of the community at time `t`: the species, the probability of being alive and the
    traits of everyone present. -/
noncomputable def census (t : Time) : Census S D :=
  (C.present t).val.map fun j => (C j).record t

/-- Sums over the census, each individual counted with its probability of being alive, are expected
    totals. -/
theorem sum_map_census (t : Time) (f : S → (D → ℝ) → ℝ) :
    ((C.census t).map fun o => o.2.1 * f o.1 o.2.2).sum =
      C.expectedTotal t fun i => f (C i).species ((C i).traitsAt t) := by
  rw [census, Multiset.map_map, Finset.sum_map_val, present, Finset.sum_filter, expectedTotal]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, Individual.record]
  split_ifs with hj
  · rfl
  · rw [le_antisymm (not_lt.mp hj) ((C j).aliveProb_nonneg t), zero_mul]

open Classical in
/-- The other individuals as individual `i` sees them at time `t`: the census of everyone else that
    is present. -/
noncomputable def others (i : ι) (t : Time) : Census S D :=
  ((C.present t).erase i).val.map fun j => (C j).record t

/-- Before its birth, an individual sees everyone. -/
theorem others_of_lt_birth {i : ι} {t : Time} (h : t < (C i).birth) :
    C.others i t = C.census t := by
  classical
  have hi : i ∉ C.present t := fun hi =>
    absurd ((C i).birth_le_of_aliveProb_pos (C.mem_present.mp hi)) (not_le.mpr h)
  rw [census, ← Finset.erase_eq_of_notMem hi]
  unfold others
  congr!

open Classical in
/-- The other individuals born by time `t`, alive or dead. -/
noncomputable def othersBornBy (i : ι) (t : Time) : Finset ι :=
  (C.bornBy t).erase i

/-- The others born by a time are those born by then, but oneself. -/
@[simp] theorem mem_othersBornBy {i j : ι} {t : Time} :
    j ∈ C.othersBornBy i t ↔ j ≠ i ∧ (C j).birth ≤ t := by
  simp [othersBornBy]

/-- Sums over the others are sums over everyone born so far but oneself, for any quantity that the
    dead do not have. -/
theorem sum_map_others {M : Type*} [AddCommGroup M] (i : ι) (t : Time)
    {f : S × ℝ × (D → ℝ) → M} (hf : ∀ s z, f (s, 0, z) = 0) :
    ((C.others i t).map f).sum =
      ∑ j ∈ C.bornBy t, f ((C j).record t) - f ((C i).record t) := by
  classical
  have h0 : ∀ j, ¬ 0 < (C j).aliveProb t → f ((C j).record t) = 0 := fun j hj => by
    rw [Individual.record, le_antisymm (not_lt.mp hj) ((C j).aliveProb_nonneg t), hf]
  have hsum : ∑ j ∈ C.bornBy t, f ((C j).record t) = ∑ j ∈ C.present t, f ((C j).record t) := by
    rw [present, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rfl
    · exact h0 j hj
  rw [others, Multiset.map_map, Finset.sum_map_val, hsum]
  change ∑ j ∈ (C.present t).erase i, f ((C j).record t) = _
  by_cases hi : i ∈ C.present t
  · rw [Finset.sum_erase_eq_sub hi]
  · rw [Finset.erase_eq_of_notMem hi, h0 i (C.mem_present.not.mp hi), sub_zero]

/-- The same in a finite community. -/
theorem sum_map_others_univ [Fintype ι] {M : Type*} [AddCommGroup M] (i : ι) (t : Time)
    {f : S × ℝ × (D → ℝ) → M} (hf : ∀ s z, f (s, 0, z) = 0) :
    ((C.others i t).map f).sum = ∑ j, f ((C j).record t) - f ((C i).record t) := by
  rw [C.sum_map_others i t hf]
  refine congrArg (· - _) (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_)
  rw [Individual.record, (C j).aliveProb_of_lt_birth (not_le.mp (C.mem_bornBy.not.mp hj)), hf]

open Classical in
/-- The expected number of other individuals of species `s` that individual `i` lives with at
    time `t`: the expected abundance of `s`, less `i` itself if it belongs to `s`. -/
theorem sum_aliveProb_others (i : ι) (t : Time) (s : S) :
    ((C.others i t).map fun o => if o.1 = s then o.2.1 else 0).sum =
      C.expectedAbundance s t - if (C i).species = s then (C i).aliveProb t else 0 := by
  rw [C.sum_map_others i t (by simp)]
  simp only [expectedAbundance, expectedTotal, mul_ite, mul_one, mul_zero]
  rfl

end Community
