module

public import GELL.Mathematics.Frequencies
public import GELL.Genetics.Quantitative.BreedingValue

@[expose] public section

/-!
# Variance decomposition (`V_A`, `V_{G - A}`, `V_Eg`, `V_Es`, and `G × E`)

Partitions phenotypic variance `P = G + E` (and `P = G + E + GE`).

**The genetic part.** `G` splits into additive and non-additive components by least-squares
projection (Fisher 1918; Falconer & Mackay 1996, ch. 7–8).

**The environmental part.** `E` splits into a general part, shared by the members of a class such
as a family, a plot or the records of one individual, and a special part, what is left
(`Var_environment_decomp`; Falconer & Mackay 1996, ch. 8–9; Lynch & Walsh 1998, ch. 6). It also
splits into what measured variables of the environment predict and what they leave out
(`Var_environment_measured_decomp`), and by source (`Var_environment_sources`). Repeated records of
the same individuals tell the special part from the rest (`Var_phenotype_within_individuals`).

**The whole.** `V_P = V_A + V_{G - A} + V_Eg + V_Es` when `Cov[G, E] = 0`
(`Var_phenotype_full_decomp_general_special`), and without any hypothesis when `G` is the mean
phenotype of each genotype (`Var_phenotype_decomp_of_genotypes`).

**Interaction.** When genotypes meet environments at random, `V_P = V_G + V_E + V_{G×E} + V_ε`,
each term read from the phenotypes (`Var_phenotype_of_crossed`). Linear reaction norms across
environments follow Gavrilets & Scheiner (1993; cf. Via & Lande 1985 for the discrete
character-state model).

## References

* Falconer, D. S. & Mackay, T. F. C. (1996). *Introduction to Quantitative Genetics* (4th ed.).
  Longman.
* Fisher, R. A. (1918). The correlation between relatives on the supposition of Mendelian
  inheritance. *Trans. R. Soc. Edinb.* 52, 399–433.
* Gavrilets, S. & Scheiner, S. M. (1993). The genetics of phenotypic plasticity. V. Evolution
  of reaction norm shape. *J. Evol. Biol.* 6, 31–48.
* Lynch, M. & Walsh, B. (1998). *Genetics and Analysis of Quantitative Traits*. Sinauer.
* Via, S. & Lande, R. (1985). Genotype-environment interaction and the evolution of phenotypic
  plasticity. *Evolution* 39, 505–522.
-/

variable {ι : Type*} [Fintype ι]

/-- Additive genetic value: least-squares projection of genotypic value `G` onto `x`. -/
noncomputable abbrev additiveGeneticValue (x genotypicValue : ι → ℝ) : ι → ℝ :=
  breedingValue x genotypicValue

/-- Non-additive genetic residual of `G` given `x` (pure dominance for a single biallelic locus;
    includes epistasis and unmodelled loci more generally). -/
noncomputable abbrev nonAdditiveGeneticDeviation (x genotypicValue : ι → ℝ) : ι → ℝ :=
  breedingResidual x genotypicValue

/-- `nonAdditiveGeneticDeviation` under its single-locus name: at one biallelic locus, with `x`
    the dosage, it is the dominance deviation (`falconer_variance_bridge`; Falconer & Mackay
    1996). Elsewhere use `nonAdditiveGeneticDeviation`, which also holds epistasis and the
    additive effects of loci that `x` leaves out. -/
noncomputable abbrev dominanceDeviation (x genotypicValue : ι → ℝ) : ι → ℝ :=
  nonAdditiveGeneticDeviation x genotypicValue

/-- A genotypic value is its additive value plus its non-additive deviation. -/
theorem genotypicValue_eq_additive_add_nonAdditive (x genotypicValue : ι → ℝ) :
    additiveGeneticValue x genotypicValue + nonAdditiveGeneticDeviation x genotypicValue =
      genotypicValue :=
  breedingValue_add_breedingResidual x genotypicValue

/-- Additive and non-additive genetic values are uncorrelated by least-squares orthogonality. -/
theorem Cov_additive_nonAdditive (x genotypicValue : ι → ℝ) :
    Cov[additiveGeneticValue x genotypicValue, nonAdditiveGeneticDeviation x genotypicValue] =
      0 := by
  rw [Cov_comm]
  exact Cov_breedingResidual_breedingValue x genotypicValue

/-- `V_G = V_A(x) + V_{G - A(x)}`, for any population. The second term is dominance variance
    only when `x` captures all additive effects at one locus; otherwise it also holds epistasis
    and the additive variance of loci that `x` leaves out. -/
theorem Var_genotypicValue_decomp (x genotypicValue : ι → ℝ) :
    Var[genotypicValue] =
      Var[additiveGeneticValue x genotypicValue] +
        Var[nonAdditiveGeneticDeviation x genotypicValue] :=
  Var_eq_Var_breedingValue_add x genotypicValue

/-- `V_P = V_G + V_E + 2 Cov[G, E]`. -/
theorem Var_phenotype_eq (phenotype genotypicValue environment : ι → ℝ)
    (h_decomp : phenotype = genotypicValue + environment) :
    Var[phenotype] = Var[genotypicValue] + Var[environment]
      + 2 * Cov[genotypicValue, environment] := by
  rw [h_decomp, Var_add]

/-- `V_P = V_A(x) + V_{G - A(x)} + V_E` when `Cov[G, E] = 0` (see `Var_genotypicValue_decomp`
    for what the middle term holds). -/
theorem Var_phenotype_full_decomp (x phenotype genotypicValue environment : ι → ℝ)
    (h_decomp : phenotype = genotypicValue + environment)
    (h_ge : Cov[genotypicValue, environment] = 0) :
    Var[phenotype] = Var[additiveGeneticValue x genotypicValue]
      + Var[nonAdditiveGeneticDeviation x genotypicValue] + Var[environment] := by
  rw [Var_phenotype_eq phenotype genotypicValue environment h_decomp, h_ge,
    Var_genotypicValue_decomp x genotypicValue]
  ring

/-! ## The environmental part

The environmental deviation `E` holds everything in the phenotype that is not the value of the
genotype. Like the genotypic value, it splits into a part that something predicts and a deviation
uncorrelated with it, so that their variances add up in any population. What predicts it is
either the class a member of the population belongs to, or measured variables of its
environment. -/

section EnvironmentalPart

variable {κ : Type*} [DecidableEq κ]

/-- General environmental value: the part of the environmental deviation that the members of a
    class share, its mean over the class `c i` of each member `i`. When the population holds
    repeated records and a class is the records of one individual, it is the permanent
    environment of the individual (`V_Eg`); when a class is a family, a nest or a plot, it is the
    common environment of its members (`V_Ec`). -/
noncomputable abbrev generalEnvironmentalValue (c : ι → κ) (environment : ι → ℝ) : ι → ℝ :=
  classMean c environment

/-- Special environmental deviation: what the general value leaves of the environmental
    deviation, the temporary or local circumstances that the members of a class do not share
    (`V_Es` among the records of an individual, `V_Ew` within families). -/
noncomputable abbrev specialEnvironmentalDeviation (c : ι → κ) (environment : ι → ℝ) : ι → ℝ :=
  environment - classMean c environment

/-- An environmental deviation is its general value plus its special deviation. -/
theorem environment_eq_general_add_special (c : ι → κ) (environment : ι → ℝ) :
    generalEnvironmentalValue c environment + specialEnvironmentalDeviation c environment =
      environment :=
  add_sub_cancel _ _

/-- General and special environments are uncorrelated: the deviations from a class mean sum to
    zero within each class. -/
theorem Cov_general_special (c : ι → κ) (environment : ι → ℝ) :
    Cov[generalEnvironmentalValue c environment, specialEnvironmentalDeviation c environment] =
      0 :=
  Cov_classMean_sub_classMean c environment environment

/-- `V_E = V_Eg + V_Es`, for any population and any classes. This partitions the variance of the
    population at hand; it does not estimate the components of a larger one. Special deviations
    drawn from a larger population do not cancel in a class of `n` members, and `V_Es / n` is then
    counted in the variance among class means (`Var_mean_of_records`). -/
theorem Var_environment_decomp (c : ι → κ) (environment : ι → ℝ) :
    Var[environment] =
      Var[generalEnvironmentalValue c environment] +
        Var[specialEnvironmentalDeviation c environment] :=
  Var_eq_Var_classMean_add c environment

/-- `V_P = V_A(x) + V_{G - A(x)} + V_Eg + V_Es` when `Cov[G, E] = 0`. -/
theorem Var_phenotype_full_decomp_general_special
    (x phenotype genotypicValue environment : ι → ℝ) (c : ι → κ)
    (h_decomp : phenotype = genotypicValue + environment)
    (h_ge : Cov[genotypicValue, environment] = 0) :
    Var[phenotype] = Var[additiveGeneticValue x genotypicValue]
      + Var[nonAdditiveGeneticDeviation x genotypicValue]
      + Var[generalEnvironmentalValue c environment]
      + Var[specialEnvironmentalDeviation c environment] := by
  rw [Var_phenotype_full_decomp x phenotype genotypicValue environment h_decomp h_ge,
    Var_environment_decomp c environment]
  ring

/-! ### Repeated records

A population of records, where `c i` is the individual that record `i` was taken from. -/

/-- **The variance within individuals is environmental.** The records of an individual share its
    genotype and its general environment, so that they differ by the special environment only:
    the phenotypic variance within individuals is `V_Es`. -/
theorem Var_phenotype_within_individuals {c : ι → κ} {phenotype genotypicValue environment : ι → ℝ}
    (h_decomp : phenotype = genotypicValue + environment)
    (hG : ∀ i j, c i = c j → genotypicValue i = genotypicValue j) :
    Var[phenotype - classMean c phenotype] =
      Var[specialEnvironmentalDeviation c environment] := by
  congr 1
  rw [h_decomp, classMean_add, classMean_eq_self hG]
  exact add_sub_add_left_eq_sub _ _ _

/-- The variance between individuals, that of their mean records, holds what lasts from one record
    to the next, genetic or not: `V_G + V_Eg`, plus twice the covariance between genotypes and
    environments. Its share of `V_P` is the repeatability of the trait (Falconer & Mackay 1996,
    ch. 8) when the general environments are known. Read from the records at hand, with `n` of
    them for each individual, `V_Eg` also holds `V_Es / n` (`Var_mean_of_records`), and the share
    exceeds the repeatability by as much. -/
theorem Var_phenotype_between_individuals {c : ι → κ}
    {phenotype genotypicValue environment : ι → ℝ}
    (h_decomp : phenotype = genotypicValue + environment)
    (hG : ∀ i j, c i = c j → genotypicValue i = genotypicValue j) :
    Var[classMean c phenotype] =
      Var[genotypicValue] + Var[generalEnvironmentalValue c environment]
        + 2 * Cov[genotypicValue, environment] := by
  rw [h_decomp, classMean_add, classMean_eq_self hG, Var_add, Cov_classMean hG]

/-- **Special environments average out, general ones do not.** Here the population is one of
    individuals, each with `n` records: its permanent value `permanent i`, genotype and general
    environment together, plus a special deviation `special j i` for each record `j`. When these
    deviations have variance `V_Es` and are uncorrelated with the permanent values and among
    records, the variance of the mean record is the variance of the permanent values plus
    `V_Es / n`. -/
theorem Var_mean_of_records {J : Type*} [Fintype J] [Nonempty J] (permanent : ι → ℝ)
    (special : J → ι → ℝ) {V_Es : ℝ} (hV : ∀ j, Var[special j] = V_Es)
    (h_perm : ∀ j, Cov[permanent, special j] = 0)
    (h_rec : ∀ j k, j ≠ k → Cov[special j, special k] = 0) :
    Var[fun i => (∑ j, (permanent i + special j i)) / Fintype.card J] =
      Var[permanent] + V_Es / Fintype.card J := by
  have hn : (Fintype.card J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmean : (fun i => (∑ j, (permanent i + special j i)) / Fintype.card J) =
      fun i => permanent i + (Fintype.card J : ℝ)⁻¹ * ∑ j, special j i := by
    funext i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  rw [hmean, Var_add', Var_const_mul, Cov_const_mul_right, Cov_finsetSum_right,
    Finset.sum_eq_zero fun j _ => h_perm j,
    Var_finsetSum_of_uncorrelated fun j _ k _ hjk => h_rec j k hjk,
    Finset.sum_congr rfl fun j _ => hV j, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-! ### Measured variables and sources -/

/-- Measured environmental value: the least-squares prediction of the environmental deviation from
    the variables `u k` that were measured, such as the drivers an individual draws or the levels
    of the pools it meets. When the phenotype responds linearly to them, it is that response
    (`Var_measuredEnvironmentalValue_of_linear`). -/
noncomputable abbrev measuredEnvironmentalValue {K : Type*} [Fintype K] (u : K → ι → ℝ)
    (environment : ι → ℝ) : ι → ℝ :=
  multipleRegressionFit u environment

/-- Unmeasured environmental deviation: the variables that were not measured, nonlinear responses
    to those that were, and developmental noise. -/
noncomputable abbrev unmeasuredEnvironmentalDeviation {K : Type*} [Fintype K] (u : K → ι → ℝ)
    (environment : ι → ℝ) : ι → ℝ :=
  multipleRegressionResidual u environment

/-- `V_E = V_{E(u)} + V_{E - E(u)}`, for any population and any measured variables `u`, correlated
    among themselves or not. -/
theorem Var_environment_measured_decomp {K : Type*} [Fintype K] (u : K → ι → ℝ)
    (environment : ι → ℝ) :
    Var[environment] =
      Var[measuredEnvironmentalValue u environment] +
        Var[unmeasuredEnvironmentalDeviation u environment] :=
  Var_eq_Var_multipleRegressionFit_add u environment

/-- **The variance that a linear response to the environment makes.** When the environmental
    deviation is a linear norm of reaction `a + ∑ k, β k u k` to the measured variables, plus a
    part uncorrelated with them, the measured variance is `∑ j, ∑ k, β j β k Cov[u j, u k]`: that
    of the variables, passed through the slopes. -/
theorem Var_measuredEnvironmentalValue_of_linear {K : Type*} [Fintype K] (u : K → ι → ℝ)
    (a : ℝ) (β : K → ℝ) {ε : ι → ℝ} (hε : ∀ k, Cov[u k, ε] = 0) :
    Var[measuredEnvironmentalValue u fun i => a + ∑ k, β k * u k i + ε i] =
      ∑ j, ∑ k, β j * β k * Cov[u j, u k] := by
  have h := multipleRegressionFit_add_of_Cov_eq_zero u (fun i => a + ∑ k, β k * u k i) ε hε
  rw [multipleRegressionFit_of_linear] at h
  rw [show (fun i => a + ∑ k, β k * u k i + ε i) = (fun i => a + ∑ k, β k * u k i) + ε from rfl,
    measuredEnvironmentalValue, h, Var_add_const]
  have h2 : (fun i => a + ∑ k, β k * u k i) = fun i => (∑ k, β k * u k i) + a :=
    funext fun i => add_comm _ _
  rw [h2, Var_add_const, ← Cov_self, Cov_finsetSum_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Cov_const_mul_left, Cov_finsetSum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Cov_const_mul_right]
  ring

/-- When the environmental deviation is the sum of the effects of several sources, such as the
    abiotic drivers, the pools and the other individuals, `V_E` is the sum of the variances of
    the sources plus the covariances between them. The covariances vanish when the sources are
    uncorrelated (`Var_finsetSum_of_uncorrelated`). -/
theorem Var_environment_sources {K : Type*} [Fintype K] [DecidableEq K] (source : K → ι → ℝ) :
    Var[fun i => ∑ k, source k i] =
      ∑ k, Var[source k] +
        ∑ j, ∑ k ∈ Finset.univ.erase j, Cov[source j, source k] := by
  rw [Var_finsetSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Cov_self]

/-! ### Genotypes and environments from the phenotypes

Above, `G` and `E` are given. They can also be read from the phenotypes of a population in which
genotypes are replicated, as clones, inbred lines or relatives with the same genotype at the loci
of interest: the value of a genotype is then the mean phenotype of the individuals that carry it
(Falconer & Mackay 1996, ch. 7). -/

/-- The genotypic value read from the phenotypes: the mean phenotype of the individuals with the
    same genotype, where `g i` is the genotype of individual `i`. -/
noncomputable abbrev genotypicMean {Γ : Type*} [DecidableEq Γ] (g : ι → Γ) (phenotype : ι → ℝ) :
    ι → ℝ :=
  classMean g phenotype

/-- The environmental deviation read from the phenotypes: the departure of each individual from the
    mean of its genotype. It is `0` for a genotype that only one individual carries. -/
noncomputable abbrev environmentalDeviation {Γ : Type*} [DecidableEq Γ] (g : ι → Γ)
    (phenotype : ι → ℝ) : ι → ℝ :=
  phenotype - classMean g phenotype

/-- **The whole phenotypic variance, without hypothesis.** With the genotypic value of an
    individual read as the mean phenotype of its genotype `g`, and the environment split by the
    classes `c`, `V_P = V_A(x) + V_{G - A(x)} + V_Eg + V_Es` in any population. Genotypes and
    environments are uncorrelated by construction: what they share is counted with the genotypes,
    and their interaction with the environments. -/
theorem Var_phenotype_decomp_of_genotypes {Γ : Type*} [DecidableEq Γ] (g : ι → Γ) (c : ι → κ)
    (x phenotype : ι → ℝ) :
    Var[phenotype] = Var[additiveGeneticValue x (genotypicMean g phenotype)]
      + Var[nonAdditiveGeneticDeviation x (genotypicMean g phenotype)]
      + Var[generalEnvironmentalValue c (environmentalDeviation g phenotype)]
      + Var[specialEnvironmentalDeviation c (environmentalDeviation g phenotype)] :=
  Var_phenotype_full_decomp_general_special x phenotype (genotypicMean g phenotype)
    (environmentalDeviation g phenotype) c (add_sub_cancel _ _).symm
    (Cov_classMean_sub_classMean g phenotype phenotype)

end EnvironmentalPart

/-! ## Genotype-by-environment interaction (`G × E`) -/

/-- `V_P = V_G + V_E + V_{G×E}` when `G`, `E`, and `GE` are pairwise uncorrelated, as they are when
    genotypes meet environments at random (`Var_phenotype_of_crossed`). -/
theorem Var_phenotype_with_GxE (P G E GE : ι → ℝ)
    (h_decomp : P = G + E + GE)
    (hGE : Cov[G, E] = 0) (hG_GE : Cov[G, GE] = 0) (hE_GE : Cov[E, GE] = 0) :
    Var[P] = Var[G] + Var[E] + Var[GE] := by
  rw [h_decomp, Var_add, Var_add, Cov_add_left, hGE, hG_GE, hE_GE]
  ring

section Crossed

variable {Γ Ω : Type*} [DecidableEq Γ] [DecidableEq Ω]

/-- The interaction read from the phenotypes: what the mean phenotype of a genotype `g i` in an
    environment `e i` owes to their encounter, beyond the mean of the genotype and that of the
    environment. -/
noncomputable def interactionDeviation (g : ι → Γ) (e : ι → Ω) (phenotype : ι → ℝ) : ι → ℝ :=
  classMean (fun i => (g i, e i)) phenotype - classMean g phenotype - classMean e phenotype +
    fun _ => 𝔼[phenotype]

/-- `V_P = V_G + V_E + V_{G×E} + V_ε`, each term read from the phenotypes: the variances among the
    means of the genotypes, among those of the environments, of their interactions, and among the
    individuals with the same genotype in the same environment. The only hypothesis is that
    genotypes and environments do not covary. -/
theorem Var_phenotype_of_classMeans (g : ι → Γ) (e : ι → Ω) (phenotype : ι → ℝ)
    (h : Cov[classMean g phenotype, classMean e phenotype] = 0) :
    Var[phenotype] = Var[classMean g phenotype] + Var[classMean e phenotype] +
      Var[interactionDeviation g e phenotype] +
        Var[phenotype - classMean (fun i => (g i, e i)) phenotype] := by
  obtain ⟨M, hM⟩ : ∃ M, M = classMean (fun i => (g i, e i)) phenotype := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = classMean g phenotype := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = classMean e phenotype := ⟨_, rfl⟩
  -- A value shared by the members of a cell covaries with the phenotype as with the cell means.
  have hcell : ∀ x : ι → ℝ, (∀ i j, (g i, e i) = (g j, e j) → x i = x j) →
      Cov[x, M] = Cov[x, phenotype] := fun x hx => hM ▸ Cov_classMean hx phenotype
  have hGM : Cov[G, M] = Var[G] := by
    rw [hcell G fun i j hij => hG ▸ classMean_congr phenotype (congrArg Prod.fst hij), hG,
      Cov_classMean_self]
  have hEM : Cov[E, M] = Var[E] := by
    rw [hcell E fun i j hij => hE ▸ classMean_congr phenotype (congrArg Prod.snd hij), hE,
      Cov_classMean_self]
  have hEG : Cov[G, E] = 0 := by rw [hG, hE]; exact h
  have hI : interactionDeviation g e phenotype = fun i => (M - G - E) i + 𝔼[phenotype] := by
    rw [hM, hG, hE]; rfl
  have hVar : Var[M - G - E] = Var[M] - Var[G] - Var[E] := by
    rw [Var_sub, Var_sub, Cov_sub_left, Cov_comm M G, hGM, Cov_comm M E, hEM, hEG]
    ring
  rw [Var_eq_Var_classMean_add (fun i => (g i, e i)) phenotype, ← hM, ← hG, ← hE, hI,
    Var_add_const, hVar]
  ring

variable [Fintype Γ] [Fintype Ω]

/-- Genotypes meet environments at random: the frequency of a genotype in an environment is the
    product of their frequencies in the population. It is the case in a crossed design, in which
    every genotype is grown in every environment equally often (`isCrossed_of_design`). -/
def IsCrossed [Nonempty ι] (g : ι → Γ) (e : ι → Ω) : Prop :=
  (FreqDist.uniform ι).map (fun i => (g i, e i)) =
    ((FreqDist.uniform ι).map g).prod ((FreqDist.uniform ι).map e)

/-- A crossed design: `R` replicates of every genotype in every environment. -/
theorem isCrossed_of_design (Γ Ω R : Type*) [Fintype Γ] [Fintype Ω] [Fintype R] [Nonempty Γ]
    [Nonempty Ω] [Nonempty R] [DecidableEq Γ] [DecidableEq Ω] :
    IsCrossed (fun i : Γ × Ω × R => i.1) fun i => i.2.1 := by
  refine FreqDist.ext_expect fun x => ?_
  rw [FreqDist.expect_prod]
  simp only [FreqDist.expect_map, FreqDist.expect_uniform, 𝔼_eq_sum, Fintype.sum_prod_type,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul,
    ← Finset.mul_sum]
  have h1 : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h2 : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h3 : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => (mul_div_cancel₀ _ h2).symm

/-- When genotypes meet environments at random, a value of the genotype and a value of the
    environment do not covary. -/
theorem Cov_eq_zero_of_isCrossed [Nonempty ι] {g : ι → Γ} {e : ι → Ω} (h : IsCrossed g e)
    (x : Γ → ℝ) (y : Ω → ℝ) : Cov[fun i => x (g i), fun i => y (e i)] = 0 := by
  have h1 := FreqDist.expect_map (FreqDist.uniform ι) (fun i => (g i, e i))
    fun c => x c.1 * y c.2
  rw [h, FreqDist.expect_prod_mul, FreqDist.expect_map, FreqDist.expect_map,
    FreqDist.expect_uniform, FreqDist.expect_uniform, FreqDist.expect_uniform] at h1
  rw [Cov_eq_sub, ← h1, sub_self]

/-- **The phenotypic variance when genotypes meet environments at random**:
    `V_P = V_G + V_E + V_{G×E} + V_ε`, each term read from the phenotypes. -/
theorem Var_phenotype_of_crossed [Nonempty ι] {g : ι → Γ} {e : ι → Ω} (h : IsCrossed g e)
    (phenotype : ι → ℝ) :
    Var[phenotype] = Var[classMean g phenotype] + Var[classMean e phenotype] +
      Var[interactionDeviation g e phenotype] +
        Var[phenotype - classMean (fun i => (g i, e i)) phenotype] :=
  Var_phenotype_of_classMeans g e phenotype
    (Cov_eq_zero_of_isCrossed h (fun γ => meanOn (Finset.univ.filter fun j => g j = γ) phenotype)
      fun η => meanOn (Finset.univ.filter fun j => e j = η) phenotype)

end Crossed

/-- Reaction-norm variance across environments `ε` (Via & Lande 1985; Gavrilets & Scheiner 1993):
    for `P_i(ε) = a_i + b_i ε + e_i` with `e` uncorrelated with `a` and `b`,
    `V_P(ε) = V_a + 2ε Cov[a, b] + ε² V_b + V_e`. -/
theorem Var_reactionNorm_GxE (ε : ℝ) (a b e : ι → ℝ)
    (hae : Cov[a, e] = 0) (hbe : Cov[b, e] = 0) :
    Var[fun i => a i + b i * ε + e i] =
      Var[a] + 2 * ε * Cov[a, b] + ε ^ 2 * Var[b] + Var[e] := by
  have hfn : (fun i => a i + b i * ε + e i) = (a + fun i => ε * b i) + e := by
    funext i; simp only [Pi.add_apply]; ring
  rw [hfn, Var_add, Var_add, Cov_add_left, hae, Cov_const_mul_left, hbe,
    Var_const_mul, Cov_const_mul_right]
  ring

/-- Without genetic variance in slope (`Var[b] = 0`), reaction-norm variance is `V_a + V_e` in
    every environment. -/
theorem Var_reactionNorm_of_no_GxE (ε : ℝ) (a b e : ι → ℝ)
    (hae : Cov[a, e] = 0) (hbe : Cov[b, e] = 0) (hb0 : Var[b] = 0) :
    Var[fun i => a i + b i * ε + e i] = Var[a] + Var[e] := by
  have hcov0 : Cov[a, b] = 0 := Cov_eq_zero_of_Var_eq_zero a hb0
  rw [Var_reactionNorm_GxE ε a b e hae hbe, hb0, hcov0]
  ring
