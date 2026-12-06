module

public import GELL.Genetics.Quantitative.BreedingValue

@[expose] public section

/-!
# Variance decomposition (`V_A`, `V_{G - A}`, `V_E`, and `G × E`)

Partitions phenotypic variance `P = G + E` (and `P = G + E + GE`), splitting `G` into additive
and non-additive components by least-squares projection (Fisher 1918; Falconer & Mackay 1996,
ch. 7–8) and handling linear reaction norms across environments (Gavrilets & Scheiner 1993;
cf. Via & Lande 1985 for the discrete character-state model).

## References

* Falconer, D. S. & Mackay, T. F. C. (1996). *Introduction to Quantitative Genetics* (4th ed.).
  Longman.
* Fisher, R. A. (1918). The correlation between relatives on the supposition of Mendelian
  inheritance. *Trans. R. Soc. Edinb.* 52, 399–433.
* Gavrilets, S. & Scheiner, S. M. (1993). The genetics of phenotypic plasticity. V. Evolution
  of reaction norm shape. *J. Evol. Biol.* 6, 31–48.
* Via, S. & Lande, R. (1985). Genotype-environment interaction and the evolution of phenotypic
  plasticity. *Evolution* 39, 505–522.
-/

variable {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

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

omit [Nonempty ι] [DiscreteMeasurableSpace ι] in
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

omit [Nonempty ι] in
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

/-! ## Genotype-by-environment interaction (`G × E`) -/

omit [Nonempty ι] in
/-- `V_P = V_G + V_E + V_{G×E}` when `G`, `E`, and `GE` are pairwise uncorrelated. -/
theorem Var_phenotype_with_GxE (P G E GE : ι → ℝ)
    (h_decomp : P = G + E + GE)
    (hGE : Cov[G, E] = 0) (hG_GE : Cov[G, GE] = 0) (hE_GE : Cov[E, GE] = 0) :
    Var[P] = Var[G] + Var[E] + Var[GE] := by
  rw [h_decomp, Var_add, Var_add, Cov_add_left, hGE, hG_GE, hE_GE]
  ring

omit [Nonempty ι] in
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
