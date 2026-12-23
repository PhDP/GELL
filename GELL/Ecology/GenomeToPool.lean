module

public import GELL.Ecology.Evolution
public import GELL.Genetics.Quantitative.GaussianSelection
public import GELL.Genetics.Quantitative.GeneticArchitecture
public import GELL.Genetics.Quantitative.VarianceDecomposition

@[expose] public section

/-!
# From genomes to pools, and back

An ecosystem that uses every layer at once. Its species are described by their quantitative
genetics (`QuantitativeSpecies`) and its resources by pools (`LinearPools`). Nothing else is given
but the founders, the abiotic drivers, whom mothers prefer, and chance: the traits, the births, the
deaths and the levels of the pools follow (`Genesis.ofSpecies`).

**Species.** A species has loci, the way they recombine, and the modes of reproduction open to each
genome. Its traits are `P = G + E` (`QuantitativeSpecies.phenotype`). The genotypic value `G` adds
the effects of the genotypes at every locus, with dominance, on each trait. The environmental
deviation `E` adds the responses to the drivers, to the pools, and to the traits of the other
individuals, of every species. Traits then make a life: the hazard grows with their mismatch with
an optimum that depends on the drivers (Lande 1976; Chevin et al. 2010), and they decide when the
individual reproduces, by which modes, and with how many offspring.

**The loop.**
* From genomes to traits. Over its whole life, everyone born in the ecosystem has the traits that
  its genome and its environment gave it (`Genesis.IsMadeOf.traitsAt_eq`).
* From traits to pools. The individuals alive change the pools by what these traits do to them
  (`Genesis.IsMadeOf.totalImpact_eq`), and the pools follow their equations while individuals are
  born and die (`Genesis.IsMadeOf.followsPools`).
* From pools to traits. The pools and the individuals alive are part of the environment in which
  the next individuals develop (`QuantitativeSpecies.environmentalDeviation`).
* From traits to births. Hazard and reproduction, with chance, decide who has offspring
  (`GELL.Ecology.Births`).
* From births to genomes. The births are produced by the individuals under the heredity of their
  species (`Genesis.IsMadeOf.isProducedBy`). From parents to offspring, gene frequencies therefore
  change by gene selection on the births, plus the deviation from fair segregation
  (`Community.IsProducedBy.alleleFrequency_sub`), and any trait changes as the Price equation says
  (`Parentage.price`).

**Variance.** The individuals of a species that are born at the same time, a cohort, developed with
the same pools and among the same individuals. Their environmental variance comes from the drivers
alone (`Genesis.Var_environmentalDeviation_cohort`), and the phenotypic variance of a trait is
`V_P = V_G + ∑ k, (B k σ k)²`, with `σ k` the standard deviation of driver `k` and `B k` the
response to it (`Genesis.IsMadeOf.Var_traitsAt_cohort`). Individuals that are born at different
times also differ by the pools and by the individuals that they met. In any sample, measured
drivers explain what the responses make of their variances and covariances
(`Genesis.Var_measuredEnvironmentalValue_driversOf`).

**What is simple here.** The traits are set before birth, as in a seed or an embryo, by the
environment met at one time, and stay the same over life. Responses are linear, and loci add their
effects, without epistasis. The generated ecosystems of `GELL.Ecology.Births` ask for none of this:
they take any development that responds with a delay.

## References

* Chevin, L.-M., Lande, R. & Mace, G. M. (2010). Adaptation, plasticity, and extinction in a
  changing environment: towards a predictive theory. *PLoS Biol.* 8, e1000357.
* Lande, R. (1976). Natural selection and random genetic drift in phenotypic evolution.
  *Evolution* 30, 314–334.
-/

open Matrix MeasureTheory

/-! ## Species made of quantitative traits -/

/-- **A species, by its quantitative genetics**: how its genomes are inherited, how a genome and an
    environment make the traits `D` of an individual, and how these traits make its life. The
    environment holds drivers `K`, pools `P`, and individuals of the species `S`. -/
structure QuantitativeSpecies (S : Type*) (L : Loci) (K P D : Type*) [Fintype D] where
  /-- How the loci recombine. -/
  recombination : Recombination L
  /-- The modes of reproduction open to each genome. -/
  modes : DiploidGenotype.MultiLocus L → Set Mode
  /-- The value of each trait without the effects of the loci. -/
  baseline : D → ℝ
  /-- The effects of the genotype at each locus on each trait, additive and of dominance. -/
  effect : D → (l : {x // x ∈ L}) → DiploidGenotype l.val → ℝ
  /-- The norm of reaction of each trait to each driver. -/
  toDrivers : Matrix D K ℝ
  /-- The norm of reaction of each trait to the level of each pool. -/
  toPools : Matrix D P ℝ
  /-- What each trait of an individual of a given species does to each trait. -/
  toOthers : S → Matrix D D ℝ
  /-- The traits that live the longest under given drivers. -/
  optimum : (K → ℝ) → D → ℝ
  /-- The strength of selection around the optimum, on each trait and on each pair of traits. -/
  selection : Matrix D D ℝ
  /-- Nothing lives longer than at the optimum. -/
  selection_posSemidef : selection.PosSemidef
  /-- The hazard at the optimum. -/
  hazard : ℝ
  /-- A hazard is never negative. -/
  hazard_nonneg : 0 ≤ hazard
  /-- When an individual with given traits reproduces, by which modes, and how many offspring it
      has. -/
  reproduction : (D → ℝ) → Reproduction

namespace QuantitativeSpecies

variable {S K P D : Type*} [Fintype K] [Fintype P] [Fintype D]

section Traits

variable {L : Loci} (sp : QuantitativeSpecies S L K P D)

/-- The genotypic value `G` of each trait: its baseline, plus the effects of the genotypes at every
    locus. -/
def genotypicValue (γ : DiploidGenotype.MultiLocus L) : D → ℝ :=
  fun d => multiLocusTrait (sp.baseline d) (sp.effect d) γ

/-- What the other individuals do to the traits: each adds the effects of its own traits, counted
    with the probability that it is alive. -/
def responseToOthers (c : Census S D) : D → ℝ :=
  (c.map fun o => o.2.1 • (sp.toOthers o.1 *ᵥ o.2.2)).sum

/-- The environmental deviation `E` of each trait: the responses to the drivers, to the pools and to
    the other individuals. -/
def environmentalDeviation (e : Environment S K P D) : D → ℝ :=
  sp.toDrivers *ᵥ e.drivers + sp.toPools *ᵥ e.pools + sp.responseToOthers e.others

/-- The phenotype that a genome develops in an environment: `P = G + E`. -/
def phenotype (γ : DiploidGenotype.MultiLocus L) (e : Environment S K P D) : D → ℝ :=
  sp.genotypicValue γ + sp.environmentalDeviation e

/-- The life of an individual whose genome `γ` developed in the environment `e`. It keeps its
    traits. Its hazard grows with their mismatch with the optimum, and it reproduces as its traits
    make it. -/
noncomputable def life (γ : DiploidGenotype.MultiLocus L) (e : Environment S K P D) :
    LifeHistory D :=
  .constant (sp.hazard + traitMismatch sp.selection sp.optimum (sp.phenotype γ e) e.drivers)
    (add_nonneg sp.hazard_nonneg (traitMismatch_nonneg sp.selection_posSemidef _ _ _))
    (sp.reproduction (sp.phenotype γ e)) (sp.phenotype γ e)

end Traits

variable {L : S → Loci} (sp : (s : S) → QuantitativeSpecies S (L s) K P D)

/-- The development of all the species: each individual develops its traits in the environment that
    it meets `δ` before its birth, as an embryo or a seed. -/
noncomputable def program (δ : ℝ) :
    LifeHistoryProgram S (fun s => DiploidGenotype.MultiLocus (L s)) K P D :=
  .early (fun s γ e => (sp s).life γ e) δ

variable [Fintype S] [DecidableEq S]

/-- The heredity of all the species: diploids that recombine and reproduce as each species does. -/
noncomputable def heredity :
    GeneticSystem (Σ s, DiploidGenotype.MultiLocus (L s)) (Σ s, Haplotype (L s)) :=
  diploidSpecies (fun s => (sp s).recombination) fun s => (sp s).modes

end QuantitativeSpecies

/-! ## The ecosystem that these species make -/

namespace Genesis

variable {S K P D F : Type*} [Fintype K] [Fintype P] [Fintype D] [Fintype S] [DecidableEq S]
  {L : S → Loci}

/-- The ecosystem that `g` generates is made of the species `sp` and of the pools `lp`: individuals
    inherit, develop, live and reproduce as their species does, and the pools have the levels `R₀`
    up to time `t₀` and follow their dynamics from then on. -/
structure IsMadeOf
    (g : Genesis S (fun s => DiploidGenotype.MultiLocus (L s)) (Σ s, Haplotype (L s)) K P D F)
    (sp : (s : S) → QuantitativeSpecies S (L s) K P D) (lp : LinearPools S K P D) (t₀ : Time)
    (R₀ : Time → P → ℝ) : Prop where
  /-- Offspring inherit the genes of their parents as their species does. -/
  sys : g.sys = QuantitativeSpecies.heredity sp
  /-- Genomes develop as their species does. -/
  dev : g.dev = QuantitativeSpecies.program sp g.delay
  /-- The pools follow their dynamics. -/
  rule : g.rule = lp.rule (fun t => (g.drivers t).mean) t₀ R₀

/-- **An ecosystem that uses every layer.** The species `sp` and the pools `lp`, with the founders,
    the drivers, and the preferences of the mothers. All that is asked of them is that development
    and gestation take some time, that nobody reproduces at birth, and that finitely many founders
    be born by any time. -/
noncomputable def ofSpecies (sp : (s : S) → QuantitativeSpecies S (L s) K P D)
    (lp : LinearPools S K P D) (t₀ : Time) (R₀ : Time → P → ℝ)
    (founder : F → Σ s, DiploidGenotype.MultiLocus (L s)) (founding : F → Time)
    (finite_founders : ∀ t, {f | founding f ≤ t}.Finite) (drivers : Time → AbioticDistribution K)
    (draw : Lineage F → Time → K → ℝ)
    (preference : (Σ s, DiploidGenotype.MultiLocus (L s)) × (D → ℝ) →
      (Σ s, DiploidGenotype.MultiLocus (L s)) × (D → ℝ) → NNReal)
    (gestation : (Σ s, DiploidGenotype.MultiLocus (L s)) → ℝ) {δ : ℝ} (delay_pos : 0 < δ)
    (delay_le_gestation : ∀ γ, δ ≤ gestation γ) {α : Age} (maturity_pos : 0 < α)
    (matures : ∀ s z m, ((sp s).reproduction z).events m (Set.Iic α) = 0) :
    Genesis S (fun s => DiploidGenotype.MultiLocus (L s)) (Σ s, Haplotype (L s)) K P D F where
  sys := QuantitativeSpecies.heredity sp
  dev := QuantitativeSpecies.program sp δ
  founder := founder
  founding := founding
  drivers := drivers
  draw := draw
  rule := lp.rule (fun t => (drivers t).mean) t₀ R₀
  gestation := gestation
  preference := preference
  delay := δ
  delay_pos := delay_pos
  dev_delay := LifeHistoryProgram.respondsWithDelay_early _ δ
  rule_causal := lp.isCausal_rule _ _ _
  delay_le_gestation := delay_le_gestation
  maturity := α
  maturity_pos := maturity_pos
  dev_matures := LifeHistoryProgram.maturesAfter_early (fun s _ _ m => matures s _ m) δ
  finite_founders := finite_founders

/-- The ecosystem built from the species `sp` and the pools `lp` is made of them. -/
theorem isMadeOf_ofSpecies (sp : (s : S) → QuantitativeSpecies S (L s) K P D)
    (lp : LinearPools S K P D) (t₀ : Time) (R₀ : Time → P → ℝ)
    (founder : F → Σ s, DiploidGenotype.MultiLocus (L s)) (founding : F → Time)
    (finite_founders : ∀ t, {f | founding f ≤ t}.Finite) (drivers : Time → AbioticDistribution K)
    (draw : Lineage F → Time → K → ℝ)
    (preference : (Σ s, DiploidGenotype.MultiLocus (L s)) × (D → ℝ) →
      (Σ s, DiploidGenotype.MultiLocus (L s)) × (D → ℝ) → NNReal)
    (gestation : (Σ s, DiploidGenotype.MultiLocus (L s)) → ℝ) {δ : ℝ} (delay_pos : 0 < δ)
    (delay_le_gestation : ∀ γ, δ ≤ gestation γ) {α : Age} (maturity_pos : 0 < α)
    (matures : ∀ s z m, ((sp s).reproduction z).events m (Set.Iic α) = 0) :
    (ofSpecies sp lp t₀ R₀ founder founding finite_founders drivers draw preference gestation
      delay_pos delay_le_gestation maturity_pos matures).IsMadeOf sp lp t₀ R₀ :=
  ⟨rfl, rfl, rfl⟩

variable {sp : (s : S) → QuantitativeSpecies S (L s) K P D} {lp : LinearPools S K P D} {t₀ : Time}
  {R₀ : Time → P → ℝ}
  {g : Genesis S (fun s => DiploidGenotype.MultiLocus (L s)) (Σ s, Haplotype (L s)) K P D F}
  {ω : Lineage F → Chance → Draw}

namespace IsMadeOf

/-! ### From genomes to traits -/

/-- **From genomes to lives.** Everyone born in the ecosystem lives one life, drawn from what its
    genome made of the environment that it met `δ` before its birth: the drivers that it drew, the
    pools, and the individuals that were alive. -/
theorem lifeHistory_eq (h : g.IsMadeOf sp lp t₀ R₀) (i : g.Born ω) :
    ((g.ecosystem ω) i).lifeHistory =
      ((sp ((g.ecosystem ω) i).species).life ((g.ecosystem ω) i).genome
        ((g.ecosystem ω).environment i (((g.ecosystem ω) i).birth - g.delay))).fromBirth.realize
          (ω i.name) := by
  have hdev := g.isRealizedDeveloped_ecosystem ω i
  rw [h.dev] at hdev
  exact hdev

/-- **From genomes to traits**: `P = G + E`. Over its life, everyone born in the ecosystem has the
    traits that the genotypes at its loci give it, plus its responses to the drivers, to the pools
    and to the other individuals. -/
theorem traitsAt_eq (h : g.IsMadeOf sp lp t₀ R₀) (i : g.Born ω) {t : Time}
    (ht : ((g.ecosystem ω) i).birth ≤ t) :
    ((g.ecosystem ω) i).traitsAt t =
      (sp ((g.ecosystem ω) i).species).genotypicValue ((g.ecosystem ω) i).genome +
        (sp ((g.ecosystem ω) i).species).environmentalDeviation
          ((g.ecosystem ω).environment i (((g.ecosystem ω) i).birth - g.delay)) := by
  rw [Individual.traitsAt, h.lifeHistory_eq i]
  exact ite_eq_left (sub_nonneg.mpr ht)

/-! ### From traits to pools -/

/-- **From traits to pools.** The individuals alive change a pool by what the traits that their
    genomes gave them do to it. -/
theorem totalImpact_eq (h : g.IsMadeOf sp lp t₀ R₀) (t : Time) (p : P) :
    (g.ecosystem ω).totalImpact lp.dynamics t p =
      ∑ i ∈ (g.ecosystem ω).present t,
        lp.dynamics.impact ((g.ecosystem ω).pools t) (g.drivers t).mean ((g.ecosystem ω) i).species
          ((sp ((g.ecosystem ω) i).species).phenotype ((g.ecosystem ω) i).genome
            ((g.ecosystem ω).environment i (((g.ecosystem ω) i).birth - g.delay))) p := by
  refine ((g.lives ω).expectedTotal_realize _ t _).trans (Finset.sum_congr rfl fun i hi => ?_)
  have hi' : ((g.ecosystem ω) i).birth ≤ t :=
    ((g.ecosystem ω) i).birth_le_of_aliveProb_pos (Community.mem_present _ |>.mp hi)
  rw [h.traitsAt_eq i hi']
  rfl

/-- **The pools follow their equations.** In an ecosystem made of these species, the level of each
    pool is its level at time `t₀`, plus what its supply and the individuals changed since, while
    they are born and die. The rates of supply, and those of an individual with given traits, only
    have to be such that they can be accumulated over time. -/
theorem followsPools (h : g.IsMadeOf sp lp t₀ R₀)
    (hinflow : ∀ p t, t₀ ≤ t →
      IntervalIntegrable (fun u => lp.inflow (g.drivers u).mean p) volume t₀ t)
    (hdecay : ∀ p t, t₀ ≤ t →
      IntervalIntegrable (fun u => lp.decay (g.drivers u).mean p) volume t₀ t)
    (hrelease : ∀ s z p t, t₀ ≤ t →
      IntervalIntegrable (fun u => lp.release (g.drivers u).mean s z p) volume t₀ t)
    (huptake : ∀ s z p t, t₀ ≤ t →
      IntervalIntegrable (fun u => lp.uptake (g.drivers u).mean s z p) volume t₀ t) :
    (g.ecosystem ω).FollowsPools lp.dynamics t₀ := by
  -- The traits of an individual change once, at its birth.
  have htraits : ∀ (i : g.Born ω) (u : Time), ((g.ecosystem ω) i).traitsAt u =
      if ((g.ecosystem ω) i).birth ≤ u then ((g.ecosystem ω) i).traitsAt
        ((g.ecosystem ω) i).birth else 0 := fun i u => by
    split_ifs with hu
    · rw [h.traitsAt_eq i hu, h.traitsAt_eq i le_rfl]
    · rw [Individual.traitsAt, h.lifeHistory_eq i]
      exact ite_eq_right fun hc => hu (sub_nonneg.mp hc)
  have hrate : ∀ (r : (K → ℝ) → S → (D → ℝ) → P → ℝ), (∀ s z p t, t₀ ≤ t →
      IntervalIntegrable (fun u => r (g.drivers u).mean s z p) volume t₀ t) →
        ∀ (i : g.Born ω) p t, t₀ ≤ t → IntervalIntegrable (fun u =>
          r (g.drivers u).mean ((g.ecosystem ω) i).species (((g.ecosystem ω) i).traitsAt u) p)
            volume t₀ t := fun r hr i p t ht => by
    have hpiece : (fun u => r (g.drivers u).mean ((g.ecosystem ω) i).species
        (((g.ecosystem ω) i).traitsAt u) p) = (Set.Ici ((g.ecosystem ω) i).birth).piecewise
          (fun u => r (g.drivers u).mean ((g.ecosystem ω) i).species
            (((g.ecosystem ω) i).traitsAt ((g.ecosystem ω) i).birth) p)
          fun u => r (g.drivers u).mean ((g.ecosystem ω) i).species 0 p := by
      funext u
      rw [htraits i u, Set.piecewise]
      simp only [Set.mem_Ici]
      split_ifs <;> rfl
    have h₁ := hr ((g.ecosystem ω) i).species
      (((g.ecosystem ω) i).traitsAt ((g.ecosystem ω) i).birth) p t ht
    have h₂ := hr ((g.ecosystem ω) i).species 0 p t ht
    rw [intervalIntegrable_iff] at h₁ h₂ ⊢
    rw [hpiece]
    exact Integrable.piecewise measurableSet_Ici.nullMeasurableSet (Integrable.integrableOn h₁)
      (Integrable.integrableOn h₂)
  refine LinearPools.followsPools (R₀ := R₀) ?_ hinflow hdecay (hrate _ hrelease) (hrate _ huptake)
  have hrule := g.followsRule_ecosystem ω
  rw [h.rule] at hrule
  exact hrule

/-! ### From births to genomes -/

/-- **From lives to births.** The births of an ecosystem made of diploid species are produced by its
    individuals, so that the theorems of `GELL.Ecology.Evolution` hold in it: from parents to their
    offspring, gene frequencies change by gene selection on the births credited to the parents, plus
    the deviation of their gametes from fair segregation
    (`Community.IsProducedBy.alleleFrequency_sub`). -/
theorem isProducedBy (h : g.IsMadeOf sp lp t₀ R₀) :
    (g.lives ω).IsProducedBy (diploidSpecies (fun s => (sp s).recombination) fun s => (sp s).modes)
      (g.parentage ω) fun i => ω i.name := by
  have hborn := g.isProducedBy ω
  rw [h.sys] at hborn
  exact hborn

end IsMadeOf

/-! ### The variance of traits -/

section Variance

variable {J : Type*} [Fintype J] (i : J → g.Born ω)

omit [DecidableEq S] in
/-- **The environmental variance that measured drivers explain.** Take any sample of the ecosystem,
    and the norm of reaction of species `s`. When what the pools and the others did to a trait is
    uncorrelated with the drivers that the individuals met, the part of the environmental variance
    that is predicted from these drivers is their variance, passed through the norm of reaction. -/
theorem Var_measuredEnvironmentalValue_driversOf (s : S) (d : D) :
    let e : J → Environment S K P D := fun j =>
      (g.ecosystem ω).environment (i j) (((g.ecosystem ω) (i j)).birth - g.delay)
    let u : K → J → ℝ := fun k j => (e j).drivers k
    (∀ k, Cov[u k, fun j => ((sp s).toPools *ᵥ (e j).pools) d +
        (sp s).responseToOthers (e j).others d] = 0) →
      Var[measuredEnvironmentalValue u fun j => (sp s).environmentalDeviation (e j) d] =
        ∑ k₁, ∑ k₂, (sp s).toDrivers d k₁ * (sp s).toDrivers d k₂ * Cov[u k₁, u k₂] := by
  intro e u hrest
  have hlinear : (fun j => (sp s).environmentalDeviation (e j) d) = fun j =>
      0 + ∑ k, (sp s).toDrivers d k * u k j + (((sp s).toPools *ᵥ (e j).pools) d +
        (sp s).responseToOthers (e j).others d) := by
    funext j
    simp only [QuantitativeSpecies.environmentalDeviation, Pi.add_apply, zero_add]
    rw [add_assoc]
    rfl
  rw [hlinear]
  exact Var_measuredEnvironmentalValue_of_linear u 0 _ hrest

variable {T : Time}

omit [DecidableEq S] [Fintype J] in
/-- **A cohort develops in one crowd.** Individuals that are born at the same time met the same
    pools and the same individuals, so that their environmental deviations differ only by what the
    drivers that each of them drew do to them. -/
theorem environmentalDeviation_cohort (hT : ∀ j, ((g.ecosystem ω) (i j)).birth = T) (s : S)
    (d : D) (j : J) :
    (sp s).environmentalDeviation ((g.ecosystem ω).environment (i j) (T - g.delay)) d =
      (∑ k, (sp s).toDrivers d k * (g.drivers (T - g.delay)).sd k *
          g.draw (i j).name (T - g.delay) k) +
        ((∑ k, (sp s).toDrivers d k * (g.drivers (T - g.delay)).mean k) +
          ((sp s).toPools *ᵥ (g.ecosystem ω).pools (T - g.delay)) d +
            (sp s).responseToOthers ((g.ecosystem ω).census (T - g.delay)) d) := by
  have hothers : (g.ecosystem ω).others (i j) (T - g.delay) =
      (g.ecosystem ω).census (T - g.delay) :=
    Community.others_of_lt_birth _ (by rw [hT j]; linarith [g.delay_pos])
  have hdrivers : ((sp s).toDrivers *ᵥ (g.ecosystem ω).driversOf (i j) (T - g.delay)) d =
      ∑ k, (sp s).toDrivers d k * (g.drivers (T - g.delay)).sd k *
        g.draw (i j).name (T - g.delay) k +
          ∑ k, (sp s).toDrivers d k * (g.drivers (T - g.delay)).mean k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (sp s).toDrivers d k * ((g.drivers (T - g.delay)).mean k +
      (g.drivers (T - g.delay)).sd k * g.draw (i j).name (T - g.delay) k) = _
    ring
  simp only [QuantitativeSpecies.environmentalDeviation, Ecosystem.environment, hothers,
    Pi.add_apply, hdrivers]
  ring

omit [DecidableEq S] in
/-- **The environmental variance of a cohort comes from the drivers alone**: it is the variance of
    what each individual drew, passed through the standard deviations of the drivers and the norm of
    reaction. -/
theorem Var_environmentalDeviation_cohort (hT : ∀ j, ((g.ecosystem ω) (i j)).birth = T) (s : S)
    (d : D) :
    Var[fun j => (sp s).environmentalDeviation
        ((g.ecosystem ω).environment (i j) (T - g.delay)) d] =
      ∑ k₁, ∑ k₂, (sp s).toDrivers d k₁ * (g.drivers (T - g.delay)).sd k₁ *
        ((sp s).toDrivers d k₂ * (g.drivers (T - g.delay)).sd k₂) *
          Cov[fun j => g.draw (i j).name (T - g.delay) k₁,
            fun j => g.draw (i j).name (T - g.delay) k₂] := by
  simp only [environmentalDeviation_cohort i hT]
  rw [Var_add_const, Var_finsetSum]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
  rw [Cov_const_mul_left, Cov_const_mul_right]
  ring

/-- **The phenotypic variance of a cohort**: `V_P = V_G + ∑ k, (B k σ k)²`. In a cohort of a
    species, when the draws are standardized, uncorrelated between drivers, and uncorrelated with
    the genotypic values, the variance of a trait is that of its genotypic values, over all the
    loci, plus a term for each driver: the square of its standard deviation times the norm of
    reaction. -/
theorem IsMadeOf.Var_traitsAt_cohort [DecidableEq K] (h : g.IsMadeOf sp lp t₀ R₀)
    (hT : ∀ j, ((g.ecosystem ω) (i j)).birth = T) {s : S}
    (hs : ∀ j, ((g.ecosystem ω) (i j)).species = s) {t : Time} (ht : T ≤ t) (d : D)
    (hdraw : ∀ k₁ k₂, Cov[fun j => g.draw (i j).name (T - g.delay) k₁,
      fun j => g.draw (i j).name (T - g.delay) k₂] = if k₁ = k₂ then 1 else 0)
    (hG : ∀ k, Cov[fun j => (sp s).genotypicValue (((g.ecosystem ω) (i j)).genomeIn (hs j)) d,
      fun j => g.draw (i j).name (T - g.delay) k] = 0) :
    Var[fun j => ((g.ecosystem ω) (i j)).traitsAt t d] =
      Var[fun j => (sp s).genotypicValue (((g.ecosystem ω) (i j)).genomeIn (hs j)) d] +
        ∑ k, ((sp s).toDrivers d k * (g.drivers (T - g.delay)).sd k) ^ 2 := by
  -- The traits of a member of species `s`, read with its genome in this species.
  have hspecies : ∀ (x : Individual S (fun s => DiploidGenotype.MultiLocus (L s)) D)
      (hx : x.species = s) (e : Environment S K P D),
      (sp x.species).genotypicValue x.genome + (sp x.species).environmentalDeviation e =
        (sp s).genotypicValue (x.genomeIn hx) + (sp s).environmentalDeviation e := by
    rintro x rfl e
    rfl
  have htraits : (fun j => ((g.ecosystem ω) (i j)).traitsAt t d) =
      (fun j => (sp s).genotypicValue (((g.ecosystem ω) (i j)).genomeIn (hs j)) d) +
        fun j => (sp s).environmentalDeviation
          ((g.ecosystem ω).environment (i j) (T - g.delay)) d := by
    funext j
    rw [h.traitsAt_eq (i j) (by rw [hT j]; exact ht), hspecies _ (hs j), hT j]
    rfl
  have hcov : Cov[fun j => (sp s).genotypicValue (((g.ecosystem ω) (i j)).genomeIn (hs j)) d,
      fun j => (sp s).environmentalDeviation
        ((g.ecosystem ω).environment (i j) (T - g.delay)) d] = 0 := by
    simp only [environmentalDeviation_cohort i hT]
    rw [Cov_add_right', Cov_const_right, add_zero, Cov_finsetSum_right]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Cov_const_mul_right, hG k, mul_zero]
  rw [htraits, Var_add, hcov, mul_zero, add_zero, Var_environmentalDeviation_cohort i hT]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hdraw, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

end Variance

end Genesis
