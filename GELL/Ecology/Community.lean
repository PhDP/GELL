module

public import GELL.Ecology.Individual

@[expose] public section

/-!
# Communities

A community is a family of individuals (`Individual`), of any number of species, and nothing else.
Time is continuous and generations overlap: individuals born at different times live together,
each at its own age, whatever its species. The members of a species are the individuals that carry
its name (`Community.members`); species can also be derived from which individuals can produce
offspring together (`GELL.Ecology.Species`).

Individuals see each other through their species, the probability that they are alive and their
traits. In expectation, each individual counts with the probability that it is alive
(`Individual.aliveProb`), which is `0` before its birth. Expected abundances are sums of these
probabilities. Expected births sum the offspring of individuals over an interval of time, each
outcrossed offspring credited half to each of its two parents, so that every birth counts once.
-/

/-- A community: a family of individuals indexed by `ι`. -/
structure Community (S : Type*) (G : S → Type*) (D : Type*) (ι : Type*) where
  /-- The individuals. -/
  individual : ι → Individual S G D

namespace Community

variable {S D ι : Type*} {G : S → Type*} (C : Community S G D ι)

instance : CoeFun (Community S G D ι) fun _ => ι → Individual S G D := ⟨individual⟩

variable [Fintype ι] [DecidableEq S]

/-- The members of species `s`: the individuals that carry its name. -/
def members (s : S) : Finset ι :=
  Finset.univ.filter fun i => (C i).species = s

/-- The expected abundance of species `s` at time `t`: the expected number of its members
    alive. -/
noncomputable def expectedAbundance (s : S) (t : Time) : ℝ :=
  ∑ i ∈ C.members s, (C i).aliveProb t

theorem expectedAbundance_nonneg (s : S) (t : Time) : 0 ≤ C.expectedAbundance s t :=
  Finset.sum_nonneg fun i _ => (C i).aliveProb_nonneg t

/-- The expected abundance of a species is at most its number of members. -/
theorem expectedAbundance_le_card (s : S) (t : Time) :
    C.expectedAbundance s t ≤ (C.members s).card := by
  calc C.expectedAbundance s t ≤ ∑ _i ∈ C.members s, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => (C i).aliveProb_le_one t
    _ = (C.members s).card := by simp

/-- The expected number of offspring of species `s` born between times `t₁` and `t₂`: those of
    each of its members, at its ages then. An outcrossed offspring has two parents, each credited
    with half of it, so every birth counts once. -/
noncomputable def expectedBirths (s : S) (t₁ t₂ : Time) : ℝ :=
  ∑ i ∈ C.members s, (C i).lifeHistory.birthsBetween ((C i).age t₁) ((C i).age t₂)

theorem expectedBirths_nonneg (s : S) (t₁ t₂ : Time) : 0 ≤ C.expectedBirths s t₁ t₂ :=
  Finset.sum_nonneg fun _ _ => LifeHistory.birthsBetween_nonneg _ _ _

section Others

variable [DecidableEq ι]

/-- The other individuals as individual `i` sees them at time `t`: the species, the probability
    of being alive, and the trait vector of everyone else. -/
noncomputable def others (i : ι) (t : Time) : Multiset (S × ℝ × (D → ℝ)) :=
  (Finset.univ.erase i).val.map fun j => ((C j).species, (C j).aliveProb t, (C j).traitsAt t)

omit [DecidableEq S] in
theorem card_others (i : ι) (t : Time) : (C.others i t).card = Fintype.card ι - 1 := by
  simp [others]

omit [DecidableEq S] in
/-- Summing over the other individuals is summing over everyone but oneself. -/
theorem sum_map_others (i : ι) (t : Time) (f : S × ℝ × (D → ℝ) → ℝ) :
    ((C.others i t).map f).sum =
      ∑ j, f ((C j).species, (C j).aliveProb t, (C j).traitsAt t) -
        f ((C i).species, (C i).aliveProb t, (C i).traitsAt t) := by
  rw [others, Multiset.map_map, Finset.sum_map_val, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  rfl

/-- The expected number of other individuals of species `s` that individual `i` lives with at
    time `t`: the expected abundance of `s`, less `i` itself if it belongs to `s`. -/
theorem sum_aliveProb_others (i : ι) (t : Time) (s : S) :
    ((C.others i t).map fun o => if o.1 = s then o.2.1 else 0).sum =
      C.expectedAbundance s t - if (C i).species = s then (C i).aliveProb t else 0 := by
  rw [sum_map_others, expectedAbundance, members, Finset.sum_filter]

end Others

end Community
