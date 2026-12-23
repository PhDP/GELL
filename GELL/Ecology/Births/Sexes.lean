module

public import GELL.Ecology.Births.Annual

@[expose] public section

/-!
# Females and males

A species that needs mates, in an ecosystem that generates its births (`Genesis.sexed`): annual
diploids with separate sexes. A generation with a male leaves `N` offspring for each female, and a
generation without a male leaves nobody (`Genesis.generationSize_sexed_succ`). One male is enough
for any number of females, because pairs are not exclusive. Founders that are all of one sex are the
only ones to ever live (`Genesis.exists_eq_founder_sexed`). This is an Allee effect in its simplest
form, and it was not assumed: it follows from heredity.
-/

open MeasureTheory

namespace Genesis

section Sexed

variable {L : Loci} (R : Recombination L) (N : ℕ) {F : Type*} [Finite F]
  (founders : F → Sex × DiploidGenotype.MultiLocus L)

/-- The life of an annual organism with separate sexes: a female bears `N` offspring at the end of
    its life, and a male can sire offspring in the middle of it. -/
noncomputable def sexedLife : Sex → LifeHistory Empty
  | .female => .annual .outcrossed 1 one_pos N 0
  | .male => .annual .sired (1 / 2) one_half_pos 1 0

/-- **Females and males.** Founders of a diploid species of annual organisms, whose sex is set by an
    X and a Y chromosome, and whose other loci recombine by `R`. A female conceives in the middle of
    its life, with one of the males alive then, all as likely, and bears `N` offspring at the end of
    it. -/
noncomputable def sexed : Genesis Unit (fun _ => Sex × DiploidGenotype.MultiLocus L)
    (SexChromosome × Haplotype L) Empty Empty Empty F where
  sys := (diploidSystem R).withSexes.unnamed
  dev _ γ _ := sexedLife N γ.1
  founder f := ⟨(), founders f⟩
  founding _ := 0
  drivers _ := ⟨0, 0, fun _ => le_rfl⟩
  draw _ _ := 0
  rule := .given Unit Empty 0
  gestation _ := 1 / 2
  preference _ _ := 1
  delay := 1 / 2
  delay_pos := one_half_pos
  dev_delay _ _ _ _ _ _ := ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  rule_causal := PoolRule.isCausal_given 0
  delay_le_gestation _ := le_rfl
  maturity := 1 / 4
  maturity_pos := by norm_num
  dev_matures _ γ _ m := by
    change (sexedLife N γ.1).reproduction.events m _ = 0
    cases γ.1
    · exact LifeHistory.events_annual_Iic _ one_pos (by norm_num) _ _ m
    · exact LifeHistory.events_annual_Iic _ one_half_pos (by norm_num) _ _ m
  finite_founders _ := Set.toFinite _

variable {R N founders} {ω : Lineage F → Chance → Draw}

/-- Females and males of this species are annual. -/
theorem isAnnual_sexed : (sexed R N founders).IsAnnual where
  founding _ := rfl
  life _ γ _ := by
    change ∃ m a ha M z, sexedLife N γ.1 = LifeHistory.annual m a ha M z ∧ _
    cases γ.1
    · exact ⟨.outcrossed, 1, one_pos, N, 0, rfl, le_rfl, fun _ => rfl⟩
    · exact ⟨.sired, 1 / 2, one_half_pos, 1, 0, rfl, one_half_lt_one.le, fun h => absurd rfl h⟩

/-- Who can mate with whom: a female, with a male that sires offspring. -/
theorem allows_sexed {p q : Σ _ : Unit, Sex × DiploidGenotype.MultiLocus L} :
    (sexed R N founders).sys.Allows .outcrossed p q ↔ p.2.1 = .female ∧ q.2.1 = .male := by
  obtain ⟨-, s, g⟩ := p
  obtain ⟨-, s', g'⟩ := q
  constructor
  · rintro ⟨-, h, -⟩
    exact ⟨(h rfl).2.1, (h rfl).2.2.1⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨?_, by simp⟩, fun _ => ⟨⟨?_, rfl⟩, rfl, rfl, trivial⟩, by simp⟩ <;>
      simp [diploidSystem]

/-- The egg of a female carries an X chromosome, and makes an individual with any gamete. -/
private theorem isSome_zygote_sexed (i : Lineage F)
    {γ₁ γ₂ : Σ _ : Unit, Sex × DiploidGenotype.MultiLocus L} (h : γ₁.2.1 = .female) :
    ((sexed R N founders).zygote ω i .outcrossed γ₁ γ₂).isSome := by
  set egg := ((sexed R N founders).sys.gametes γ₁).draw (ω i .egg) with hegg
  set sperm := ((sexed R N founders).sys.gametes γ₂).draw (ω i .sperm)
  have hX : egg.1 = .X := by
    have hpos : 0 < ((sexed R N founders).sys.gametes γ₁).prob egg := FreqDist.draw_pos _ _
    change 0 < γ₁.2.1.gametes.prob egg.1 * ((diploidSystem R).gametes γ₁.2.2).prob egg.2 at hpos
    have hsex := pos_of_mul_pos_left hpos (FreqDist.nonneg _ _)
    rw [h] at hsex
    by_contra hne
    simp [Sex.gametes, FreqDist.pure, hne] at hsex
  change (((SexChromosome.sex egg.1 sperm.1).bind fun s =>
    (some (DiploidGenotype.MultiLocus.ofHaplotypes egg.2 sperm.2)).map (Prod.mk s)).map
      (Sigma.mk (β := fun _ : Unit => Sex × DiploidGenotype.MultiLocus L) ())).isSome
  rw [hX]
  cases sperm.1 <;> rfl

/-- The brood of a member of generation `n`: `N` offspring for a female, conceived with a male alive
    in the middle of its life, and none without a male. -/
private theorem isSome_newborn_sexed {n : ℕ} {p : Lineage F} {b : Newborn _ F}
    (hb : (sexed R N founders).newborn ω ((sexed R N founders).history ω) p = some b)
    (hp : p.generation = n) (m : Mode) (l k : ℕ) :
    ((sexed R N founders).newborn ω ((sexed R N founders).history ω) (.offspring p m l k)).isSome ↔
      m = .outcrossed ∧ l = 0 ∧ k < N ∧ b.genotype.2.1 = .female ∧
        ∃ i : (sexed R N founders).Born ω, i.name.generation = n ∧
          i.newborn.genotype.2.1 = .male := by
  classical
  have hg := isAnnual_sexed (R := R) (N := N) (founders := founders)
  set g := sexed R N founders with hgdef
  have hnew : g.newborn ω (g.history ω) (.offspring p m l k) =
      g.offspring ω (g.history ω) p b m l k := by
    rw [newborn, hb]
    rfl
  have hlife : (g.individual (g.history ω) p b).lifeHistory = sexedLife N b.genotype.2.1 := rfl
  -- The middle of the mother's life, when she conceives.
  have hmid : ∀ c, g.offspring ω (g.history ω) p b m l k = some c →
      c.birth - g.gestation b.genotype = n + 1 / 2 := fun c hc => by
    rw [hg.birth_eq (hnew.trans hc), Lineage.generation, hp]
    change ((n + 1 : ℕ) : ℝ) - 1 / 2 = _
    push_cast
    ring
  rw [hnew, Option.isSome_iff_exists]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨hk, -, γ, hγ, -⟩ := offspring_eq_some_iff.mp hc
    have hbear := (of_offspring_eq_some hc).2
    rw [hlife] at hk
    have hfemale : b.genotype.2.1 = .female := by
      by_contra hne
      have hmale : b.genotype.2.1 = .male := by
        cases h : b.genotype.2.1
        · exact absurd h hne
        · rfl
      rw [hmale, sexedLife, LifeHistory.broodSize_annual _ _ one_half_lt_one.le] at hk
      split_ifs at hk with h
      · rw [h.1] at hbear
        exact absurd hbear (by decide)
      · exact absurd hk (Nat.not_lt_zero k)
    rw [hfemale, sexedLife, LifeHistory.broodSize_annual _ _ le_rfl] at hk
    split_ifs at hk with h
    · refine ⟨h.1, h.2, hk, hfemale, ?_⟩
      rcases conception_eq_some_iff.mp hγ with ⟨hm, -⟩ | ⟨-, q, v, hsire, hv, -⟩
      · rw [h.1] at hm
        exact absurd hm (by decide)
      · rw [hmid c hc] at hsire hv
        obtain ⟨-, -, v', hv', -, hallows⟩ := of_sire_eq_some hsire
        obtain rfl := Option.some.inj (hv.symm.trans hv')
        obtain ⟨b', hb', -, rfl⟩ := history_eq_some_iff.mp hv
        exact ⟨.mk hb', ((hg.history_ne_none_iff n q).mp (by rw [hv]; simp)).2, by
          rw [Born.newborn_mk]
          exact (allows_sexed.mp hallows).2⟩
    · exact absurd hk (Nat.not_lt_zero k)
  · rintro ⟨rfl, rfl, hk, hfemale, i, hi, hmale⟩
    -- The male is alive in the middle of the mother's life, and can sire her offspring.
    have hx : g.history ω (n + 1 / 2) i.name ≠ none :=
      (hg.history_ne_none_iff n i.name).mpr ⟨i.2, hi⟩
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hx
    have hmate : i.name ∈ g.mates (g.history ω (n + 1 / 2)) p b.genotype := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, hg.mem_names_iff.mpr ⟨i.2, hi⟩⟩, v,
        hv, ?_⟩
      · rintro hip
        rw [i.newborn_eq_of (hip ▸ hb), hfemale] at hmale
        cases hmale
      · obtain ⟨b', hb', -, rfl⟩ := history_eq_some_iff.mp hv
        obtain rfl := i.newborn_eq_of hb'
        refine ⟨?_, allows_sexed.mpr ⟨hfemale, hmale⟩⟩
        change (sexedLife N i.newborn.genotype.2.1).reproduction.BreedsAt .sired _
        rw [hmale, hg.birth_eq hb', hi, add_sub_cancel_left]
        intro ε hε
        have hmem : (1 / 2 : ℝ) ∈ Set.Ioc (1 / 2 - ε) (1 / 2) := ⟨by linarith, le_rfl⟩
        rw [sexedLife, LifeHistory.annual, Reproduction.events_semelparous, ite_eq_left rfl,
          Measure.dirac_apply_of_mem hmem]
        exact one_pos
    have hT : g.eventTime ω (g.history ω) p b .outcrossed 0 - g.gestation b.genotype =
        n + 1 / 2 := by
      rw [eventTime, hlife, hfemale, sexedLife, LifeHistory.annual,
        Reproduction.eventAge_semelparous, ite_eq_left ⟨rfl, rfl⟩, EReal.toReal_coe,
        hg.birth_eq hb, hp]
      change (n + 1 - 1 / 2 : ℝ) = _
      ring
    have hweight : ∀ q ∈ g.mates (g.history ω (n + 1 / 2)) p b.genotype,
        g.mateWeight (g.history ω) p b (n + 1 / 2) q = 1 := fun q hq => by
      obtain ⟨-, v', hv', -⟩ := Finset.mem_filter.mp hq
      rw [mateWeight, hv']
      rfl
    have hpick := pickFrom_isSome (s := g.mates (g.history ω (n + 1 / 2)) p b.genotype)
      (w := g.mateWeight (g.history ω) p b (n + 1 / 2))
      (Finset.sum_pos (fun q hq => by rw [hweight q hq]; exact one_pos) ⟨_, hmate⟩)
      (ω p (.mate 0))
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hpick
    have hsire : g.sire ω (g.history ω) p b 0 (n + 1 / 2) = some q := by
      rw [sire, ite_eq_left (by rw [hg.birth_eq hb, hp]; linarith), hq]
    obtain ⟨-, -, v', hv', -⟩ := of_sire_eq_some hsire
    obtain ⟨γ, hγ⟩ := Option.isSome_iff_exists.mp
      (isSome_zygote_sexed (R := R) (N := N) (founders := founders) (ω := ω)
        (.offspring p .outcrossed 0 k) (γ₂ := v'.genotype) hfemale)
    refine ⟨⟨γ, g.eventTime ω (g.history ω) p b .outcrossed 0, .outcrossed p q (n + 1 / 2) 0 k⟩,
      offspring_eq_some_iff.mpr ⟨?_, rfl, v'.genotype, conception_eq_some_iff.mpr (.inr
        ⟨rfl, q, v', by rw [hT]; exact hsire, by rw [hT]; exact hv', by rw [hT], rfl⟩), hγ⟩⟩
    rwa [hlife, hfemale, sexedLife, LifeHistory.broodSize_annual _ _ le_rfl,
      ite_eq_left ⟨rfl, rfl⟩]

open Classical in
/-- **One male is enough, and none is not.** In every outcome of the draws, a generation with a male
    leaves `N` offspring for each female, and a generation without a male is the last one. -/
theorem generationSize_sexed_succ (ω : Lineage F → Chance → Draw) (n : ℕ) :
    (sexed R N founders).generationSize ω (n + 1) =
      if ∃ i : (sexed R N founders).Born ω, i.name.generation = n ∧
          i.newborn.genotype.2.1 = .male then
        {i : (sexed R N founders).Born ω | i.name.generation = n ∧
          i.newborn.genotype.2.1 = .female}.encard * N
      else 0 := by
  have hg := isAnnual_sexed (R := R) (N := N) (founders := founders)
  set male := ∃ i : (sexed R N founders).Born ω, i.name.generation = n ∧
    i.newborn.genotype.2.1 = .male
  rw [hg.generationSize_eq, hg.encard_generation n fun b => b.genotype.2.1 = .female,
    hg.card_names_succ (fun _ => .outcrossed) (fun p => if (∃ b, (sexed R N founders).newborn ω
      ((sexed R N founders).history ω) p = some b ∧ b.genotype.2.1 = .female) ∧ male then N else 0)
      fun p hp m l k => ?_]
  · by_cases hm : male
    · simp only [hm, and_true, ↓reduceIte, Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_zero,
        add_zero]
      push_cast
      congr!
    · simp [hm]
  · obtain ⟨hs, hgen⟩ := hg.mem_names_iff.mp hp
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
    rw [isSome_newborn_sexed hb hgen]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    split_ifs with h
    · obtain ⟨⟨b', hb', hf⟩, hm⟩ := h
      obtain rfl := Option.some.inj (hb.symm.trans hb')
      exact and_iff_left ⟨hf, hm⟩
    · exact iff_of_false (fun hc => h ⟨⟨b, hb, hc.2.1⟩, hc.2.2⟩) (Nat.not_lt_zero k)

open Classical in
/-- Founders with a male among them leave `N` offspring for each female, and founders without a male
    leave nobody. -/
theorem generationSize_sexed_one (ω : Lineage F → Chance → Draw) :
    (sexed R N founders).generationSize ω 1 =
      if ∃ f, (founders f).1 = .male then Nat.card {f // (founders f).1 = .female} * N else 0 := by
  -- The members of the first generation, by sex, are the founders.
  let ind : F → (sexed R N founders).Born ω := fun f =>
    .mk (i := .founder f) (b := ⟨⟨(), founders f⟩, 0, .founder⟩) rfl
  have hsex : ∀ f, (ind f).newborn.genotype.2 = founders f := fun f => rfl
  have hind : ∀ i : (sexed R N founders).Born ω, i.name.generation = 0 → ∃ f, ind f = i := by
    rintro ⟨i, hi⟩ h0
    cases i with
    | founder f => exact ⟨f, rfl⟩
    | offspring p m n k => exact absurd h0 (Nat.succ_ne_zero _)
  have hinj : Function.Injective fun f : {f // (founders f).1 = .female} => ind f :=
    fun f f' h => Subtype.ext (Lineage.founder.inj (congrArg Born.name h))
  have hrange : {i : (sexed R N founders).Born ω | i.name.generation = 0 ∧
      i.newborn.genotype.2.1 = .female} =
        Set.range fun f : {f // (founders f).1 = .female} => ind f := by
    ext i
    constructor
    · rintro ⟨h0, hf⟩
      obtain ⟨f, rfl⟩ := hind i h0
      exact ⟨⟨f, by rwa [hsex] at hf⟩, rfl⟩
    · rintro ⟨f, rfl⟩
      exact ⟨rfl, by rw [hsex]; exact f.2⟩
  have hmale : (∃ i : (sexed R N founders).Born ω, i.name.generation = 0 ∧
      i.newborn.genotype.2.1 = .male) ↔ ∃ f, (founders f).1 = .male := by
    constructor
    · rintro ⟨i, h0, hm⟩
      obtain ⟨f, rfl⟩ := hind i h0
      exact ⟨f, by rwa [hsex] at hm⟩
    · rintro ⟨f, hf⟩
      exact ⟨ind f, rfl, by rw [hsex]; exact hf⟩
  have h := generationSize_sexed_succ (R := R) (N := N) (founders := founders) ω 0
  rw [zero_add] at h
  rw [h, hrange, hinj.encard_range, ENat.card_eq_coe_natCard]
  simp only [hmale]
  split_ifs <;> push_cast <;> rfl

/-- **Founders of one sex are the last of their kind**: nobody else is ever born. -/
theorem exists_eq_founder_sexed (h : ∀ f f', (founders f).1 = (founders f').1)
    (i : (sexed R N founders).Born ω) : ∃ f, i.name = .founder f := by
  refine Born.exists_eq_founder (fun f m hm _ σ => ?_) (fun f f' _ hff => ?_) i
  · change (sexedLife N (founders f).1).reproduction.events m = 0
    obtain ⟨h₁, h₂⟩ := Mode.mem_solitary.mp hm
    cases (founders f).1
    · rw [sexedLife, LifeHistory.annual, Reproduction.events_semelparous, ite_eq_right h₁]
    · rw [sexedLife, LifeHistory.annual, Reproduction.events_semelparous, ite_eq_right h₂]
  · obtain ⟨hf, hf'⟩ := allows_sexed.mp hff
    have := (hf.symm.trans (h f f')).trans hf'
    cases this

end Sexed

end Genesis
