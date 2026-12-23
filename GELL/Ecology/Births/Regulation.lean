module

public import GELL.Ecology.Births.Annual

@[expose] public section

/-!
# The regulation of numbers

What keeps the number of individuals of an ecosystem in bounds? In an ecosystem that generates its
births, numbers and their stability follow from what the individuals do. Here everyone is an annual
clone, of any species (`Genesis.annualClones`). It is born in conditions of its own, which give it
its traits, sees the others in the middle of its life, and leaves at the end of it a number of
offspring that depends on its species, on its conditions and on the others. The next generation is
the sum of these broods (`Genesis.card_filter_annualClones_succ`), in every outcome of the draws.

**Individuals that are all alike cannot regulate their numbers.** Take any number of species, with
any interactions, and let the individuals of a species that live at the same time live in the same
conditions, as they do in models made of species. They see the same others, and leave the same
number of offspring. This number is whole, so that each generation of the species is a multiple of
every one before it (`Genesis.speciesSize_dvd`), and a number other than zero that it exceeds once
is never seen again (`Genesis.speciesSize_ne`): from there, the species keeps its number,
multiplies, or disappears. To come back from `N + 1` individuals to `N`, some have to leave fewer
offspring than others.

Alone, `N` clones that count each other follow `N (n + 1) = N n * φ (N n - 1)`
(`Genesis.generationSize_crowded`): the difference equations by which population ecology describes
density dependence are the consequence of what individuals do. With `φ n = 2 - n`, two individuals
replace each other for ever (`Genesis.generationSize_regulated`), and three leave nobody
(`Genesis.generationSize_overcrowded`). Ecology calls this a scramble: what is shared equally is
enough for everyone, or for nobody.

**Individuals that differ can.** In a contest (`Genesis.contest`), the `k` individuals that live in
the best conditions leave `b` offspring each, and the others none. When everyone draws conditions of
its own, numbers grow by a factor `b` each year until all the places are taken, and stay at `b k`
(`Genesis.generationSize_contest_succ`). They come back there from any other number, however many
species there are and however large `b k` is (`Genesis.generationSize_contest`). Under the same
rule, individuals that live in the same conditions grow in number without limit
(`Genesis.generationSize_contest_of_equal`). What regulates the numbers is the variation that the
environment makes among individuals.

Genomes and luck also make individuals differ. Nothing is left to luck here: the number of offspring
of each individual is certain, given what it meets.

That the dynamics of populations rest on differences among individuals, such as unequal access to
resources, was argued by Łomnicki (1988). Scramble and contest are the two forms of competition of
Nicholson (1954).

## References

* Łomnicki, A. (1988). *Population Ecology of Individuals*. Princeton University Press.
* Nicholson, A. J. (1954). An outline of the dynamics of animal populations. *Aust. J. Zool.* 2,
  9–65.
-/

namespace Genesis

/-! ## Annual clones of any species -/

section AnnualClones

variable {S K D F : Type*} [Finite F]

/-- **Annual clones of any species.** The founders `F` are of the species `species`. Everyone is
    born in conditions of its own, `cond`, which give it the traits `z` of its species, and breeds
    at the end of its life. The number `φ` of its offspring depends on its species, on its
    conditions, and on the others alive in the middle of its life. -/
noncomputable def annualClones (species : F → S) (cond : Lineage F → K → ℝ)
    (z : S → (K → ℝ) → D → ℝ) (φ : S → (K → ℝ) → Census S D → ℕ) :
    Genesis S (fun _ => Unit) Unit K Empty D F where
  sys := clonalSystem (Σ _ : S, Unit)
  dev s _ σ := .annual .clonal 1 one_pos (φ s (σ 0).drivers (σ (1 / 2)).others)
    fun a => if 1 / 2 ≤ a then z s (σ 0).drivers else 0
  founder f := ⟨species f, ()⟩
  founding _ := 0
  drivers _ := ⟨0, 1, fun _ => zero_le_one⟩
  draw i _ := cond i
  rule := .given S D 0
  gestation _ := 1 / 2
  preference _ _ := 0
  delay := 1 / 2
  delay_pos := one_half_pos
  dev_delay s _ σ σ' a hσ := by
    refine ⟨rfl, ?_, fun m => ⟨?_, rfl⟩⟩
    · change (if 1 / 2 ≤ a then z s (σ 0).drivers else 0) =
        if 1 / 2 ≤ a then z s (σ' 0).drivers else 0
      split_ifs with ha
      · rw [hσ 0 (by linarith)]
      · rfl
    · change (if a ∈ (if m = .clonal then {1} else ∅ : Finset Age) then PMF.pure _ else _) =
        if a ∈ (if m = .clonal then {1} else ∅ : Finset Age) then PMF.pure _ else _
      by_cases ha : a ∈ (if m = .clonal then {1} else ∅ : Finset Age)
      · have ha1 : a = 1 := by
          split_ifs at ha
          · exact Finset.mem_singleton.mp ha
          · exact absurd ha (Finset.notMem_empty a)
        rw [hσ 0 (by rw [ha1]; norm_num), hσ (1 / 2) (by rw [ha1]; norm_num)]
      · rw [ite_eq_right ha, ite_eq_right ha]
  rule_causal := PoolRule.isCausal_given 0
  delay_le_gestation _ := le_rfl
  maturity := 1 / 2
  maturity_pos := one_half_pos
  dev_matures _ _ _ m := LifeHistory.events_annual_Iic _ one_pos one_half_lt_one _ _ m
  finite_founders _ := Set.toFinite _

variable {species : F → S} {cond : Lineage F → K → ℝ} {z : S → (K → ℝ) → D → ℝ}
  {φ : S → (K → ℝ) → Census S D → ℕ} {ω : Lineage F → Chance → Draw}

/-- Annual clones are annual. -/
theorem isAnnual_annualClones : (annualClones species cond z φ).IsAnnual where
  founding _ := rfl
  life _ _ _ := ⟨.clonal, 1, one_pos, _, _, rfl, le_rfl, fun _ => rfl⟩

private theorem drivers_annualClones (x : Time → Roster (fun _ : S => Unit) D F) (i : Lineage F)
    (t : Time) : ((annualClones species cond z φ).environment x i t).drivers = cond i := by
  funext k
  change (0 : ℝ) + 1 * cond i k = _
  ring

/-- Everyone is of the species of the founder that it descends from. -/
theorem genotype_annualClones {x : Time → Roster (fun _ : S => Unit) D F} {i : Lineage F}
    {b : Newborn (fun _ : S => Unit) F}
    (h : (annualClones species cond z φ).newborn ω x i = some b) :
    b.genotype = ⟨species i.path.1, ()⟩ := by
  induction i generalizing b with
  | founder f =>
    rw [← Option.some.inj h]
    rfl
  | offspring p m n k ih =>
    obtain ⟨b', hb', ho⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨-, -, γ, hγ, hz⟩ := offspring_eq_some_iff.mp ho
    rcases conception_eq_some_iff.mp hγ with ⟨_, hm, -⟩ | ⟨-, q, v, hsire, -⟩
    · obtain rfl : m = .clonal := hm
      exact (Option.some.inj hz).symm.trans (ih hb')
    · obtain ⟨-, -, v', -, -, hallows⟩ := of_sire_eq_some hsire
      exact absurd hallows.1 (by simp [annualClones, clonalSystem])

/-- Who is born among annual clones: the offspring of those that are born, as many as their
    conditions and the others that they saw let them have. -/
theorem isSome_newborn_annualClones {p : Lineage F} {b : Newborn (fun _ : S => Unit) F}
    {x : Time → Roster (fun _ : S => Unit) D F}
    (hp : (annualClones species cond z φ).newborn ω x p = some b) (m : Mode) (n k : ℕ) :
    ((annualClones species cond z φ).newborn ω x (.offspring p m n k)).isSome ↔
      m = .clonal ∧ n = 0 ∧
        k < φ (species p.path.1) (cond p) ((x (b.birth + 1 / 2)).others p) := by
  set g := annualClones species cond z φ
  have hnew : g.newborn ω x (.offspring p m n k) = g.offspring ω x p b m n k := by
    simp [newborn, hp]
  have hbrood : (g.individual x p b).lifeHistory.broodSize (ω p) m n = if m = .clonal ∧ n = 0 then
      φ (species p.path.1) (cond p) ((x (b.birth + 1 / 2)).others p) else 0 := by
    refine (LifeHistory.broodSize_annual _ one_pos le_rfl _ _ _ _).trans ?_
    rw [drivers_annualClones, genotype_annualClones hp]
    rfl
  rw [hnew, Option.isSome_iff_exists]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨hk, -⟩ := offspring_eq_some_iff.mp hc
    rw [hbrood] at hk
    split_ifs at hk with h
    · exact ⟨h.1, h.2, hk⟩
    · exact absurd hk (Nat.not_lt_zero k)
  · rintro ⟨rfl, rfl, hk⟩
    refine ⟨⟨b.genotype, g.eventTime ω x p b .clonal 0, .alone ⟨.clonal, by decide⟩ p 0 k⟩,
      offspring_eq_some_iff.mpr ⟨?_, rfl, b.genotype,
        conception_eq_some_iff.mpr (.inl ⟨by decide, rfl, rfl, rfl⟩), rfl⟩⟩
    rwa [hbrood, ite_eq_left ⟨rfl, rfl⟩]

open Classical in
/-- What an individual sees in the middle of its life: the species of the others of its generation,
    that they are alive, and the traits that their conditions gave them. -/
theorem others_annualClones (ω : Lineage F → Chance → Draw) (n : ℕ) (i : Lineage F) :
    ((annualClones species cond z φ).history ω (n + 1 / 2)).others i =
      (((annualClones species cond z φ).history ω (n + 1 / 2)).names.erase i).val.map
        fun j => (species j.path.1, 1, z (species j.path.1) (cond j)) := by
  have hg := isAnnual_annualClones (species := species) (cond := cond) (z := z) (φ := φ)
  refine Roster.others_eq_map (fun j hj => ?_) i
  obtain ⟨hs, hgen⟩ := hg.mem_names_iff.mp hj
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp ((hg.history_ne_none_iff n j).mpr ⟨hs, hgen⟩)
  obtain ⟨b, hb, -, rfl⟩ := history_eq_some_iff.mp hv
  have hz : ((annualClones species cond z φ).individual
      ((annualClones species cond z φ).history ω) j b).traitsAt (n + 1 / 2) =
        z (species j.path.1) (cond j) := by
    change (if (1 / 2 : ℝ) ≤ n + 1 / 2 - b.birth then z b.genotype.1 _ else 0) = _
    rw [hg.birth_eq hb, hgen, add_sub_cancel_left, ite_eq_left le_rfl, drivers_annualClones,
      genotype_annualClones hb]
  rw [hv, Option.map_some, Present.record]
  simp only [hz, genotype_annualClones hb]

/-- Two individuals of the same species that live in the same conditions see the same others. -/
theorem others_eq_of_alike {n : ℕ} {i j : Lineage F}
    (hi : i ∈ ((annualClones species cond z φ).history ω (n + 1 / 2)).names)
    (hj : j ∈ ((annualClones species cond z φ).history ω (n + 1 / 2)).names)
    (hs : species i.path.1 = species j.path.1) (hc : cond i = cond j) :
    ((annualClones species cond z φ).history ω (n + 1 / 2)).others i =
      ((annualClones species cond z φ).history ω (n + 1 / 2)).others j := by
  classical
  rw [others_annualClones, others_annualClones, Finset.erase_val, Finset.erase_val,
    Multiset.map_erase_of_mem _ _ hi, Multiset.map_erase_of_mem _ _ hj, hs, hc]

open Classical in
/-- **Numbers follow from lives.** The members of a generation are as many as the offspring that
    those of the one before leave, each given its species, its conditions, and the others that it
    sees. The same holds for the lineages with a property `Q` that they keep. -/
theorem card_filter_annualClones_succ (ω : Lineage F → Chance → Draw) (n : ℕ)
    {Q : Lineage F → Prop} (hQ : ∀ p m l k, Q (.offspring p m l k) ↔ Q p) :
    (((annualClones species cond z φ).history ω ((n + 1 : ℕ) + 1 / 2)).names.filter Q).card =
      ∑ i ∈ ((annualClones species cond z φ).history ω (n + 1 / 2)).names.filter Q,
        φ (species i.path.1) (cond i)
          (((annualClones species cond z φ).history ω (n + 1 / 2)).others i) := by
  have hg := isAnnual_annualClones (species := species) (cond := cond) (z := z) (φ := φ)
  refine hg.card_filter_names_succ (fun _ => .clonal) _ (fun p hp m l k => ?_) hQ
  obtain ⟨hs, hgen⟩ := hg.mem_names_iff.mp hp
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
  rw [isSome_newborn_annualClones hb, hg.birth_eq hb, hgen]

private theorem card_names_succ (ω : Lineage F → Chance → Draw) (n : ℕ) :
    ((annualClones species cond z φ).history ω ((n + 1 : ℕ) + 1 / 2)).names.card =
      ∑ i ∈ ((annualClones species cond z φ).history ω (n + 1 / 2)).names,
        φ (species i.path.1) (cond i)
          (((annualClones species cond z φ).history ω (n + 1 / 2)).others i) := by
  simpa using card_filter_annualClones_succ (species := species) (cond := cond) (z := z) (φ := φ)
    ω n (Q := fun _ => True) fun _ _ _ _ => Iff.rfl

/-- The first generation is that of the founders. -/
private theorem card_names_zero :
    ((annualClones species cond z φ).history ω ((0 : ℕ) + 1 / 2)).names.card = Nat.card F := by
  classical
  have := Fintype.ofFinite F
  rw [isAnnual_annualClones.names_zero, Finset.card_image_of_injective _ fun f f' h => by
    cases h; rfl, Finset.card_univ, Nat.card_eq_fintype_card]

/-! ## Individuals that are all alike -/

open Classical in
/-- A species has as many members in generation `n` as there are descendants of its founders alive
    in the middle of year `n`. -/
private theorem speciesSize_annualClones (ω : Lineage F → Chance → Draw) (n : ℕ) (s : S) :
    (annualClones species cond z φ).speciesSize ω n s =
      (((annualClones species cond z φ).history ω (n + 1 / 2)).names.filter fun i =>
        species i.path.1 = s).card := by
  have hg := isAnnual_annualClones (species := species) (cond := cond) (z := z) (φ := φ)
  rw [speciesSize, hg.encard_generation n fun b => b.genotype.1 = s]
  congr 2
  refine Finset.filter_congr fun i hi => ?_
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hg.mem_names_iff.mp hi).1
  constructor
  · rintro ⟨b', hb', h⟩
    rwa [genotype_annualClones hb'] at h
  · exact fun h => ⟨b, hb, by rwa [genotype_annualClones hb]⟩

/-- **Individuals that are all alike leave the same number of offspring.** Take any number of
    species, with any interactions `φ`. When the individuals of a species that live at the same time
    live in the same conditions, which may change from one year to the next, the number of
    individuals of this species is, in each generation, a multiple of what it was in any generation
    before. -/
theorem speciesSize_dvd (h : ∀ i j, species i.path.1 = species j.path.1 →
      i.generation = j.generation → cond i = cond j) (s : S) {n m : ℕ} (hnm : n ≤ m) :
    (annualClones species cond z φ).speciesSize ω n s ∣
      (annualClones species cond z φ).speciesSize ω m s := by
  classical
  have hg := isAnnual_annualClones (species := species) (cond := cond) (z := z) (φ := φ)
  rw [speciesSize_annualClones, speciesSize_annualClones]
  refine Nat.cast_dvd_cast ?_
  induction m, hnm using Nat.le_induction with
  | base => exact dvd_rfl
  | succ m _ ih =>
    refine ih.trans ?_
    rw [card_filter_annualClones_succ ω m (Q := fun i => species i.path.1 = s)
      fun _ _ _ _ => Iff.rfl]
    rcases Finset.eq_empty_or_nonempty (((annualClones species cond z φ).history ω
      (m + 1 / 2)).names.filter fun i => species i.path.1 = s) with h0 | ⟨i₀, hi₀⟩
    · rw [h0, Finset.sum_empty]
      exact dvd_zero _
    · -- They all see what `i₀` sees, and leave as many offspring.
      obtain ⟨hi₀, hs₀⟩ := Finset.mem_filter.mp hi₀
      have hbrood : ∀ i ∈ ((annualClones species cond z φ).history ω (m + 1 / 2)).names.filter
          fun i => species i.path.1 = s, φ (species i.path.1) (cond i)
            (((annualClones species cond z φ).history ω (m + 1 / 2)).others i) =
              φ s (cond i₀) (((annualClones species cond z φ).history ω (m + 1 / 2)).others i₀) :=
        fun i hi => by
          obtain ⟨hi, hs⟩ := Finset.mem_filter.mp hi
          have hsi := hs.trans hs₀.symm
          have hc := h i i₀ hsi ((hg.mem_names_iff.mp hi).2.trans (hg.mem_names_iff.mp hi₀).2.symm)
          rw [others_eq_of_alike hi hi₀ hsi hc, hc, hs]
      rw [Finset.sum_congr rfl hbrood, Finset.sum_const, smul_eq_mul]
      exact dvd_mul_right _ _

/-- **Species of individuals that are all alike cannot regulate their numbers.** Whatever makes the
    individuals of a species leave fewer offspring when they are more, if those that live at the
    same time live in the same conditions, a number other than zero that the species exceeds once
    is never seen again. -/
theorem speciesSize_ne (h : ∀ i j, species i.path.1 = species j.path.1 →
      i.generation = j.generation → cond i = cond j) {s : S} {N n m : ℕ} (hN : N ≠ 0)
    (hlt : N < (annualClones species cond z φ).speciesSize ω n s) (hnm : n ≤ m) :
    (annualClones species cond z φ).speciesSize ω m s ≠ N := by
  intro hm
  obtain ⟨c, hc⟩ := speciesSize_dvd (z := z) (φ := φ) (ω := ω) h s hnm
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [hm, mul_zero] at hc
    exact hN (by exact_mod_cast hc)
  have hle : (annualClones species cond z φ).speciesSize ω n s ≤ N := by
    rw [← hm, hc]
    exact le_mul_of_one_le_right zero_le (Order.one_le_iff_ne_zero.mpr hc0)
  exact absurd hle (not_le.mpr hlt)

end AnnualClones

/-! ### Clones that count each other -/

section Crowded

variable (φ : ℕ → ℕ) (F : Type*) [Finite F]

/-- **Clones that count each other.** Founders `F` of a clone, in which an individual that sees `n`
    others in the middle of its life leaves `φ n` offspring. -/
noncomputable def crowded : Genesis Unit (fun _ => Unit) Unit Empty Empty Empty F :=
  annualClones (fun _ => ()) 0 0 fun _ _ c => φ (Multiset.card c)

variable {φ F}

/-- **Density dependence follows from lives.** Among clones that count each other, `N` individuals
    each see `N - 1` others, and leave `N * φ (N - 1)` offspring. The number of individuals of each
    generation follows this recursion, in every outcome of the draws. -/
theorem generationSize_crowded {N : ℕ → ℕ} (h0 : N 0 = Nat.card F)
    (hN : ∀ n, N (n + 1) = N n * φ (N n - 1)) (ω : Lineage F → Chance → Draw) (n : ℕ) :
    (crowded φ F).generationSize ω n = N n := by
  classical
  rw [crowded, isAnnual_annualClones.generationSize_eq]
  norm_cast
  induction n with
  | zero => rw [card_names_zero, h0]
  | succ n ih =>
    rw [card_names_succ, Finset.sum_congr rfl fun i hi => by
      rw [others_annualClones, Multiset.card_map, Finset.card_val, Finset.card_erase_of_mem hi, ih],
      Finset.sum_const, smul_eq_mul, ih, hN]

/-- **A clone that keeps its number.** When an individual leaves two offspring if it is alone, one
    if it sees one other, and none if it sees more, one founder gives two individuals, which replace
    each other for ever: nobody set this number from outside. -/
theorem generationSize_regulated (ω : Lineage Unit → Chance → Draw) (n : ℕ) :
    (crowded (fun n => 2 - n) Unit).generationSize ω n = if n = 0 then 1 else 2 := by
  have h := generationSize_crowded (F := Unit) (φ := fun n => 2 - n)
    (N := fun n => if n = 0 then 1 else 2) (by simp) (fun n => by
      by_cases hn : n = 0 <;> simp [hn]) ω n
  rw [h]
  split_ifs <;> rfl

/-- **One more, and nobody is left.** Three individuals of the clone that keeps two
    (`generationSize_regulated`) each see two others, and leave no offspring. -/
theorem generationSize_overcrowded (ω : Lineage (Fin 3) → Chance → Draw) (n : ℕ) :
    (crowded (fun n => 2 - n) (Fin 3)).generationSize ω (n + 1) = 0 := by
  have h := generationSize_crowded (F := Fin 3) (φ := fun n => 2 - n)
    (N := fun n => if n = 0 then 3 else 0) (by simp) (fun n => by
      by_cases hn : n = 0 <;> simp [hn]) ω (n + 1)
  simpa using h

end Crowded

/-! ## Individuals that differ -/

/-- In a finite set whose members have different values, `k` members have fewer than `k` others
    above them, or all of them when there are fewer than `k`. -/
private theorem card_filter_card_lt {α : Type*} [DecidableEq α] {q : α → ℝ}
    (hq : Function.Injective q) (k : ℕ) (A : Finset α) :
    (A.filter fun i => (A.filter fun j => q i < q j).card < k).card = min A.card k := by
  induction A using Finset.induction_on_min_value q with
  | empty => simp
  | insert a s ha hmin ih =>
    -- The lowest one, `a`, has all the others above it, and is above none of them.
    have hs : ∀ i ∈ s, (insert a s).filter (fun j => q i < q j) = s.filter fun j => q i < q j :=
      fun i hi => by rw [Finset.filter_insert, ite_eq_right (not_lt.mpr (hmin i hi))]
    have ha' : (insert a s).filter (fun j => q a < q j) = s := by
      rw [Finset.filter_insert, ite_eq_right (lt_irrefl _)]
      exact Finset.filter_true_of_mem fun j hj =>
        lt_of_le_of_ne (hmin j hj) (hq.ne fun h => ha (h ▸ hj))
    rw [Finset.filter_insert, ha', Finset.filter_congr fun i hi => by rw [hs i hi]]
    have hnot : a ∉ s.filter fun i => (s.filter fun j => q i < q j).card < k :=
      fun h => ha (Finset.mem_of_mem_filter a h)
    split_ifs with h
    · rw [Finset.card_insert_of_notMem hnot, ih, Finset.card_insert_of_notMem ha]
      omega
    · rw [ih, Finset.card_insert_of_notMem ha]
      omega

section Contest

variable {S F : Type*} [Finite F] (species : F → S) (quality : Lineage F → ℝ) (b k : ℕ)

open Classical in
/-- **A contest.** Annual clones of any species, each of which lives in conditions of a given
    `quality`, such as those of the place where a seed lands. An individual leaves `b` offspring
    when fewer than `k` of the others live in better conditions than its own, and none otherwise. -/
noncomputable def contest : Genesis S (fun _ => Unit) Unit Unit Empty Unit F :=
  annualClones species (fun i _ => quality i) (fun _ κ => κ) fun _ κ c =>
    if (c.countP fun o => κ () < o.2.2 ()) < k then b else 0

variable {species quality b k} {ω : Lineage F → Chance → Draw}

/-- A contest is annual. -/
theorem isAnnual_contest : (contest species quality b k).IsAnnual := isAnnual_annualClones

open Classical in
/-- Those who leave offspring are those with fewer than `k` others in better conditions. -/
private theorem card_names_contest_succ (n : ℕ) :
    ((contest species quality b k).history ω ((n + 1 : ℕ) + 1 / 2)).names.card =
      (((contest species quality b k).history ω (n + 1 / 2)).names.filter fun i =>
        (((contest species quality b k).history ω (n + 1 / 2)).names.filter fun j =>
          quality i < quality j).card < k).card * b := by
  rw [contest, card_names_succ]
  set A := ((annualClones species (fun i _ => quality i) (fun _ κ => κ) fun _ κ c =>
    if (c.countP fun o => κ () < o.2.2 ()) < k then b else 0).history ω (n + 1 / 2)).names
  have hcount : ∀ i, ((A.erase i).val.map fun j =>
      (species j.path.1, (1 : ℝ), fun _ : Unit => quality j)).countP (fun o =>
        quality i < o.2.2 ()) = (A.filter fun j => quality i < quality j).card := fun i => by
    rw [Multiset.countP_map, ← Finset.filter_val, Finset.card_val]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun hj => absurd h.2 (hj ▸ lt_irrefl _), h.1⟩, h.2⟩⟩
  rw [Finset.sum_congr rfl fun i _ => by rw [others_annualClones, hcount i], ← Finset.sum_filter,
    Finset.sum_const, smul_eq_mul]

omit [Finite F] in
/-- Everyone can live in conditions of its own: names are countably many. -/
theorem exists_injective_quality [Countable F] :
    ∃ quality : Lineage F → ℝ, Function.Injective quality := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Lineage F)
  exact ⟨fun i => f i, Nat.cast_injective.comp hf⟩

/-- **Differences regulate numbers.** In a contest between individuals that all live in different
    conditions, each generation is `b` times as large as the one before until the `k` places are
    taken, and has `b k` members from then on. -/
theorem generationSize_contest_succ (hq : Function.Injective quality)
    (ω : Lineage F → Chance → Draw) (n : ℕ) :
    (contest species quality b k).generationSize ω (n + 1) =
      (min (b ^ (n + 1) * Nat.card F) (b * k) : ℕ) := by
  classical
  have hsucc : ∀ n : ℕ, ((contest species quality b k).history ω
      ((n + 1 : ℕ) + 1 / 2)).names.card =
        b * min ((contest species quality b k).history ω (n + 1 / 2)).names.card k := fun n => by
    rw [card_names_contest_succ, card_filter_card_lt hq, mul_comm]
  rw [isAnnual_contest.generationSize_eq]
  norm_cast
  induction n with
  | zero =>
    rw [hsucc, contest, card_names_zero, zero_add, pow_one, Nat.mul_min_mul_left]
  | succ n ih =>
    rw [hsucc, ih, ← Nat.mul_min_mul_left, ← Nat.mul_min_mul_left, ← mul_assoc, ← pow_succ']
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · have : b * k ≤ b * (b * k) := Nat.mul_le_mul_left b (Nat.le_mul_of_pos_left k hb)
      omega

/-- **Numbers come back.** In a contest between individuals that all live in different conditions
    and leave at least two offspring when they win, there are `b k` individuals after `k` years,
    however many founders there were and whatever their species. -/
theorem generationSize_contest [Nonempty F] (hq : Function.Injective quality) (hb : 2 ≤ b)
    (ω : Lineage F → Chance → Draw) {n : ℕ} (hn : k < n) :
    (contest species quality b k).generationSize ω n = (b * k : ℕ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
  rw [Nat.succ_eq_add_one, generationSize_contest_succ hq]
  congr 1
  refine min_eq_right ?_
  rw [pow_succ', mul_assoc]
  refine Nat.mul_le_mul_left b ?_
  calc k ≤ n := Nat.lt_succ_iff.mp hn
    _ ≤ 2 ^ n := Nat.lt_two_pow_self.le
    _ ≤ b ^ n := Nat.pow_le_pow_left hb n
    _ ≤ b ^ n * Nat.card F := Nat.le_mul_of_pos_right _ Nat.card_pos

/-- **Without differences, the same rule regulates nothing.** In a contest between individuals that
    live in the same conditions when they live at the same time, nobody is worse off than anyone
    else, everyone leaves `b` offspring, and numbers grow without limit. -/
theorem generationSize_contest_of_equal
    (hq : ∀ i j, i.generation = j.generation → quality i = quality j) (hk : 0 < k)
    (ω : Lineage F → Chance → Draw) (n : ℕ) :
    (contest species quality b k).generationSize ω n = (b ^ n * Nat.card F : ℕ) := by
  classical
  have hg := isAnnual_contest (species := species) (quality := quality) (b := b) (k := k)
  rw [hg.generationSize_eq]
  norm_cast
  induction n with
  | zero => rw [contest, card_names_zero, pow_zero, one_mul]
  | succ n ih =>
    have hall : ∀ i ∈ ((contest species quality b k).history ω (n + 1 / 2)).names,
        (((contest species quality b k).history ω (n + 1 / 2)).names.filter fun j =>
          quality i < quality j).card < k := fun i hi => by
      rwa [Finset.filter_false_of_mem fun j hj => (hq i j ((hg.mem_names_iff.mp hi).2.trans
        (hg.mem_names_iff.mp hj).2.symm)).not_lt, Finset.card_empty]
    rw [card_names_contest_succ, Finset.filter_true_of_mem hall, ih, pow_succ]
    ring

end Contest

end Genesis
