module

public import GELL.Ecology.Births
public import GELL.Genetics.Population.Offspring

@[expose] public section

/-!
# Evolution in an ecosystem

What births do to the genes of a species. The births of a community are produced by its individuals
(`Community.IsProducedBy`), in the ecosystems that generate them (`Genesis.isProducedBy`) and in any
other. When its species are diploids (`diploidSpecies`), the offspring `B` of a set of parents `A`
of one species are a brood in the sense of population genetics
(`Community.IsProducedBy.exists_brood`): each is made of two gametes, one from each parent, or both
from the parent that reproduces alone, whatever the modes of reproduction, the recombination and the
time at which each is born. The realized fitness of a parent in this brood is what births credit it
with (`BirthCredit.fitness`).

The theorems of population genetics then hold in the ecosystem. From the parents to their offspring,
the frequency of an allele changes by gene selection on the credited births, plus the deviation of
the gametes from fair segregation (`Community.IsProducedBy.alleleFrequency_sub`). Selection is not
given: it is whatever made some of the individuals leave more offspring than others, among them the
other individuals and the pools.

Segregation is fair on average. Over the draws of its two gametes, an outcrossed offspring is drawn
from the family of its parents (`integral_zygote_diploidSpecies`), and the mean of a trait to which
alleles add their effects is that of its parents (`integral_zygote_additive`).

The same births give the Price equation for any property of individuals, such as what they take from
a pool (`Parentage.price`).
-/

open MeasureTheory

/-! ## The births of a community as a brood -/

namespace Community.IsProducedBy

variable {S D ι : Type*} [Fintype S] [DecidableEq S] {L : S → Loci}
  {C : Community S (fun s => DiploidGenotype.MultiLocus (L s)) D ι} {par : Parentage ι}
  {ω : ι → Chance → Draw} {R : (s : S) → Recombination (L s)}
  {M : (s : S) → DiploidGenotype.MultiLocus (L s) → Set Mode}

open Classical in
/-- An individual born to parents of species `s` is of this species, and is made of two gametes. The
    credit of each parent for its birth is the share of these gametes that it gave. -/
theorem exists_gametes (h : C.IsProducedBy (diploidSpecies R M) par ω) {A : Finset ι} {c : ι}
    (hc : par c ≠ .founder) (hcA : ∀ a, par.IsParent a c → a ∈ A) {s : S}
    (hA : ∀ i ∈ A, (C i).species = s) :
    ∃ (hs : (C c).species = s) (a b : A) (h₁ h₂ : Haplotype (L s)),
      IsGameteOf h₁ ((C a).genomeIn (hA a a.2)) ∧ IsGameteOf h₂ ((C b).genomeIn (hA b b.2)) ∧
        (C c).genomeIn hs = DiploidGenotype.MultiLocus.ofHaplotypes h₁ h₂ ∧
          ∀ i : A, par.birthCredit c i =
            ((if a = i then 1 else 0) + (if b = i then 1 else 0)) / 2 := by
  -- The two gametes, given the genotypes of the parents.
  have key : ∀ (m : Mode) (a b : A), (diploidSpecies R M).IsOffspring m (C a).genotype
      (C b).genotype (C c).genotype → ∃ (hs : (C c).species = s) (h₁ h₂ : Haplotype (L s)),
        IsGameteOf h₁ ((C a).genomeIn (hA a a.2)) ∧
          IsGameteOf h₂ (m.secondParent ((C a).genomeIn (hA a a.2))
            ((C b).genomeIn (hA b b.2))) ∧
              (C c).genomeIn hs = DiploidGenotype.MultiLocus.ofHaplotypes h₁ h₂ :=
    fun m a b ho => by
      rw [(C a).genotype_eq (hA a a.2), (C b).genotype_eq (hA b b.2)] at ho
      obtain ⟨h₁, h₂, ha, hb, he⟩ := exists_gametes_of_isOffspring_diploidSpecies ho
      have hs : (C c).species = s := congrArg Sigma.fst he
      rw [(C c).genotype_eq hs] at he
      exact ⟨hs, h₁, h₂, ha, hb, eq_of_heq (Sigma.mk.inj he).2⟩
  rcases hpar : par c with _ | ⟨m, p, n, k⟩ | ⟨p, q, t, n, k⟩
  · exact absurd hpar hc
  · have hp : p ∈ A := hcA p (by rw [Parentage.IsParent, hpar]; rfl)
    obtain ⟨hs, h₁, h₂, ha, hb, he⟩ := key m ⟨p, hp⟩ ⟨p, hp⟩ (h.genotype_alone hpar)
    refine ⟨hs, ⟨p, hp⟩, ⟨p, hp⟩, h₁, h₂, ha, ?_, he, fun i => ?_⟩
    · rcases m with ⟨m, hm⟩
      cases m <;> exact hb
    · simp only [Parentage.birthCredit, hpar, Subtype.ext_iff]
      split_ifs <;> norm_num
  · have hp : p ∈ A := hcA p (by rw [Parentage.IsParent, hpar]; exact .inl rfl)
    have hq : q ∈ A := hcA q (by rw [Parentage.IsParent, hpar]; exact .inr rfl)
    obtain ⟨hs, h₁, h₂, ha, hb, he⟩ := key _ ⟨p, hp⟩ ⟨q, hq⟩ (h.genotype_outcrossed hpar)
    refine ⟨hs, ⟨p, hp⟩, ⟨q, hq⟩, h₁, h₂, ha, hb, he, fun i => ?_⟩
    simp only [Parentage.birthCredit, hpar, Subtype.ext_iff]
    split_ifs <;> norm_num

/-- The offspring of parents of species `s` are of this species. -/
theorem species_eq (h : C.IsProducedBy (diploidSpecies R M) par ω) {A B : Finset ι}
    (hAB : par.BornTo A B) {s : S} (hA : ∀ i ∈ A, (C i).species = s) :
    ∀ c ∈ B, (C c).species = s :=
  fun c hc => (h.exists_gametes (hAB c hc).1 (hAB c hc).2 hA).choose

open Classical in
/-- **The births of a community are a brood.** The offspring `B` of parents `A` of species `s` are
    each made of two gametes of these parents, and the realized fitness of a parent in this brood is
    what births credit it with. -/
theorem exists_brood (h : C.IsProducedBy (diploidSpecies R M) par ω) {A B : Finset ι}
    (hAB : par.BornTo A B) {s : S} (hA : ∀ i ∈ A, (C i).species = s) :
    ∃ b : Brood (fun i : A => (C i).genomeIn (hA i i.2)) B,
      (∀ c : B, b.genome c = (C c).genomeIn (h.species_eq hAB hA c c.2)) ∧
        ∀ i : A, b.realizedFitness i = BirthCredit.fitness par.birthCredit B i := by
  choose hs a b h₁ h₂ ha hb he hcredit using fun c : B =>
    h.exists_gametes (hAB c c.2).1 (hAB c c.2).2 hA
  refine ⟨⟨fun c => (a c, b c), fun c => (h₁ c, h₂ c), ha, hb⟩, fun c => (he c).symm, fun i => ?_⟩
  rw [Brood.realizedFitness, Brood.gametesFrom, Finset.sum_div, BirthCredit.fitness,
    ← Finset.sum_coe_sort B]
  exact Finset.sum_congr rfl fun c _ => (hcredit c i).symm

/-- The brood that the offspring `B` of parents `A` of species `s` make: the gametes that made each
    of them, and the parents that gave them. -/
noncomputable def brood (h : C.IsProducedBy (diploidSpecies R M) par ω) {A B : Finset ι}
    (hAB : par.BornTo A B) {s : S} (hA : ∀ i ∈ A, (C i).species = s) :
    Brood (fun i : A => (C i).genomeIn (hA i i.2)) B :=
  (h.exists_brood hAB hA).choose

open Classical in
/-- **Gene frequencies in an ecosystem.** From parents `A` of species `s` to their offspring `B`,
    the frequency of an allele changes by gene selection on the births credited to the parents, plus
    the deviation of their gametes from fair segregation. This holds for any number of loci, however
    linked, and whichever way each offspring was produced. -/
theorem alleleFrequency_sub (h : C.IsProducedBy (diploidSpecies R M) par ω) {A B : Finset ι}
    [Nonempty A] [Nonempty B] (hAB : par.BornTo A B) {s : S} (hA : ∀ i ∈ A, (C i).species = s)
    (l : {x // x ∈ L s}) (a : Allele l.val) :
    let W : A → ℝ := fun i => BirthCredit.fitness par.birthCredit B i
    let g : A → DiploidGenotype l.val := fun i => ((C i).genomeIn (hA i i.2)).at l
    (alleleFreqOfPop fun c : B => ((C c).genomeIn (h.species_eq hAB hA c c.2)).at l).freq a -
        (alleleFreqOfPop g).freq a =
      diploidGeneSelection a g W + (1 / 𝔼[W]) * 𝔼[fun i => W i *
        ((h.brood hAB hA).transmittedShare l a i - diploidAlleleShare a (g i))] := by
  intro W g
  obtain ⟨hgenome, hfitness⟩ := (h.exists_brood hAB hA).choose_spec
  have hW : W = (h.brood hAB hA).realizedFitness := funext fun i => (hfitness i).symm
  have hB : (fun c : B => ((C c).genomeIn (h.species_eq hAB hA c c.2)).at l) =
      fun c => ((h.brood hAB hA).genome c).at l := funext fun c => by rw [← hgenome c]; rfl
  rw [hW, hB]
  exact (h.brood hAB hA).alleleFrequency_offspring_sub l a

end Community.IsProducedBy

/-! ## Segregation is fair on average -/

section Families

variable {S : Type*} [Fintype S] [DecidableEq S] {L : S → Loci} {R : (s : S) → Recombination (L s)}
  {M : (s : S) → DiploidGenotype.MultiLocus (L s) → Set Mode} {s : S}
  (p q : DiploidGenotype.MultiLocus (L s))

/-- **An outcrossed offspring is drawn from the family of its parents.** Over the draws of the egg
    and of the sperm (`Genesis.zygote`), the mean of any property `x` of the genotype of an
    offspring is its mean in the family of the two parents. -/
theorem integral_zygote_diploidSpecies (x : (Σ s, DiploidGenotype.MultiLocus (L s)) → ℝ) :
    ∫ u : Draw, ∫ v : Draw, ((diploidSpecies R M).zygote .outcrossed ⟨s, p⟩
        (((diploidSpecies R M).gametes ⟨s, p⟩).draw u)
          (((diploidSpecies R M).gametes ⟨s, q⟩).draw v)).elim 0 x =
      (DiploidGenotype.MultiLocus.cross (R s) p q).expect fun c => x ⟨s, c⟩ := by
  have hinner : ∀ γ₁ : Σ s, Haplotype (L s),
      ∫ v : Draw, ((diploidSpecies R M).zygote .outcrossed ⟨s, p⟩ γ₁
        (((diploidSpecies R M).gametes ⟨s, q⟩).draw v)).elim 0 x =
      ((diploidSpecies R M).gametes ⟨s, q⟩).expect fun γ₂ =>
        ((diploidSpecies R M).zygote .outcrossed ⟨s, p⟩ γ₁ γ₂).elim 0 x := fun γ₁ =>
    FreqDist.integral_draw _ fun γ₂ =>
      ((diploidSpecies R M).zygote .outcrossed ⟨s, p⟩ γ₁ γ₂).elim 0 x
  simp only [hinner]
  rw [FreqDist.integral_draw _ fun γ₁ => ((diploidSpecies R M).gametes ⟨s, q⟩).expect fun γ₂ =>
      ((diploidSpecies R M).zygote .outcrossed ⟨s, p⟩ γ₁ γ₂).elim 0 x,
    DiploidGenotype.MultiLocus.expect_cross]
  refine (FreqDist.expect_map _ _ _).trans (congrArg _ (funext fun h₁ => ?_))
  refine (FreqDist.expect_map _ _ _).trans (congrArg _ (funext fun h₂ => ?_))
  have hfuse : (diploidSpecies R M).zygote .outcrossed ⟨s, p⟩ ⟨s, h₁⟩ ⟨s, h₂⟩ =
      some ⟨s, DiploidGenotype.MultiLocus.ofHaplotypes h₁ h₂⟩ := dite_eq_left rfl
  rw [hfuse]
  rfl

/-- **Offspring are like their parents, on average.** For a trait to which alleles add their
    effects, those `β s` of the species, the mean over the draws of the egg and of the sperm is the
    mean of the two parents, whatever the number of loci and however they are linked. -/
theorem integral_zygote_additive (z₀ : S → ℝ)
    (β : (s : S) → (l : {x // x ∈ L s}) × Allele l.val → ℝ) :
    ∫ u : Draw, ∫ v : Draw, ((diploidSpecies R M).zygote .outcrossed ⟨s, p⟩
        (((diploidSpecies R M).gametes ⟨s, p⟩).draw u)
          (((diploidSpecies R M).gametes ⟨s, q⟩).draw v)).elim 0
            (fun γ => z₀ γ.1 + ∑ a, β γ.1 a * γ.2.dosage a) =
      ((z₀ s + ∑ a, β s a * p.dosage a) + (z₀ s + ∑ a, β s a * q.dosage a)) / 2 := by
  rw [integral_zygote_diploidSpecies]
  exact DiploidGenotype.MultiLocus.expect_cross_additive (R s) p q (z₀ s) (β s)

end Families
