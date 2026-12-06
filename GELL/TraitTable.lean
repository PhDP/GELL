module

public import Mathlib.Data.Fintype.Fin
public import GELL.Traits
public import GELL.Mathematics.PopStatistics

@[expose] public section

/-!
# Trait tables

Rows of individuals (or species, allele copies, ...) with a value for every trait, and typed
readers that extract numerical columns. A threshold column holds the observed state; the
bridge to the liability model (Wright 1934; Falconer 1965) takes the latent liability as a
separate vector.

## References

* Falconer, D. S. (1965). The inheritance of liability to certain diseases, estimated from the
  incidence among relatives. *Ann. Hum. Genet.* 29, 51–76.
* Wright, S. (1934). An analysis of variability in number of digits in an inbred strain of
  guinea pigs. *Genetics* 19, 506–536.
-/

/-- A table of rows (individuals, species, allele copies, ...), each carrying a value for
    every trait in `names`. -/
structure TraitTable (names : Finset String) where
  size : ℕ
  row : Fin size → Traits names

/-- The value of trait `name` for row `i`. -/
def TraitTable.trait {names : Finset String} (tt : TraitTable names)
    (i : Fin tt.size) (name : String) (h : name ∈ names) : TraitValue :=
  tt.row i ⟨name, h⟩

/-! ### Reading a column

Extracting a numerical column requires a proof (`ReadableBy`) that every row has the expected
`TraitValue` kind. -/

/-- Every row supplies a value for trait `name` when read through `r`. -/
def TraitTable.ReadableBy {names : Finset String} {α : Type*} (tt : TraitTable names)
    (name : String) (h : name ∈ names) (r : TraitValue → Option α) : Prop :=
  ∀ i, (r (tt.trait i name h)).isSome

/-- The column of trait `name` read through `r`, given that every row supplies a value. -/
def TraitTable.colBy {names : Finset String} {α : Type*} (tt : TraitTable names)
    (name : String) (h : name ∈ names) (r : TraitValue → Option α)
    (hc : tt.ReadableBy name h r) : Fin tt.size → α :=
  fun i => (r (tt.trait i name h)).get (hc i)

/-- What a column holds is exactly what the reader saw: extraction loses nothing. -/
theorem TraitTable.read_colBy {names : Finset String} {α : Type*} (tt : TraitTable names)
    (name : String) (h : name ∈ names) (r : TraitValue → Option α)
    (hc : tt.ReadableBy name h r) (i : Fin tt.size) :
    r (tt.trait i name h) = some (tt.colBy name h r hc i) :=
  (Option.some_get (hc i)).symm

/-! ### The five kinds -/

/-- Trait `name` is continuous in every row. This is the hypothesis that lets a continuous
    trait enter the Price theorem directly; counts, threshold expression, and coded categories
    enter through `meristicCol`, `affectedCol`, and `indicatorCol`. -/
abbrev TraitTable.IsContinuousCol {names : Finset String} (tt : TraitTable names)
    (name : String) (h : name ∈ names) : Prop :=
  tt.ReadableBy name h TraitValue.continuous?

/-- The column of a continuous trait. -/
def TraitTable.continuousCol {names : Finset String} (tt : TraitTable names)
    (name : String) (h : name ∈ names) (hc : tt.IsContinuousCol name h) : Fin tt.size → ℝ :=
  tt.colBy name h TraitValue.continuous? hc

/-- Trait `name` is meristic in every row. -/
abbrev TraitTable.IsMeristicCol {names : Finset String} (tt : TraitTable names)
    (name : String) (h : name ∈ names) : Prop :=
  tt.ReadableBy name h TraitValue.meristic?

/-- The column of a meristic trait, as real numbers: a count really is a number. -/
def TraitTable.meristicCol {names : Finset String} (tt : TraitTable names)
    (name : String) (h : name ∈ names) (hc : tt.IsMeristicCol name h) : Fin tt.size → ℝ :=
  fun i => ((tt.colBy name h TraitValue.meristic? hc i : ℕ) : ℝ)

/-- Trait `name` is a threshold trait in every row. -/
abbrev TraitTable.IsThresholdCol {names : Finset String} (tt : TraitTable names)
    (name : String) (h : name ∈ names) : Prop :=
  tt.ReadableBy name h TraitValue.affected?

/-- The observed state of a threshold trait, coded `1` (expressed) or `0`. -/
def TraitTable.affectedCol {names : Finset String} (tt : TraitTable names)
    (name : String) (h : name ∈ names) (hc : tt.IsThresholdCol name h) : Fin tt.size → ℝ :=
  fun i => if tt.colBy name h TraitValue.affected? hc i then 1 else 0

/-- Trait `name` is categorical in every row. -/
abbrev TraitTable.IsCategoricalCol {names : Finset String} (tt : TraitTable names)
    (name : String) (h : name ∈ names) : Prop :=
  tt.ReadableBy name h TraitValue.categorical?

/-- The levels of a categorical trait. Levels are not numbers; use `indicatorCol` to code
    them against a chosen level. -/
def TraitTable.levelCol {names : Finset String} (tt : TraitTable names)
    (name : String) (h : name ∈ names) (hc : tt.IsCategoricalCol name h) : Fin tt.size → String :=
  tt.colBy name h TraitValue.categorical? hc

/-- A categorical trait dummy-coded at `level`. -/
def TraitTable.indicatorCol {names : Finset String} (tt : TraitTable names)
    (name : String) (h : name ∈ names) (hc : tt.IsCategoricalCol name h) (level : String) :
    Fin tt.size → ℝ :=
  fun i => TraitValue.dummy level (tt.levelCol name h hc i)

/-- Trait `name` is a label in every row. -/
abbrev TraitTable.IsLabelCol {names : Finset String} (tt : TraitTable names)
    (name : String) (h : name ∈ names) : Prop :=
  tt.ReadableBy name h TraitValue.label?

/-- The labels of a column, for grouping rows by species, population or family. Labels never
    become numbers. -/
def TraitTable.labelCol {names : Finset String} (tt : TraitTable names)
    (name : String) (h : name ∈ names) (hc : tt.IsLabelCol name h) : Fin tt.size → String :=
  tt.colBy name h TraitValue.label? hc

/-- On a continuous column, what the row stores is exactly the constructor applied to what
    the column reads back. -/
theorem TraitTable.trait_eq_continuous {names : Finset String} (tt : TraitTable names)
    (name : String) (h : name ∈ names) (hc : tt.IsContinuousCol name h) (i : Fin tt.size) :
    tt.trait i name h = .continuous (tt.continuousCol name h hc i) :=
  TraitValue.eq_continuous_of_continuous? (tt.read_colBy name h TraitValue.continuous? hc i)

/-- A label column cannot be read as continuous. -/
theorem TraitTable.not_isContinuousCol_of_isLabelCol {names : Finset String}
    (tt : TraitTable names) (hsize : 0 < tt.size) (name : String) (h : name ∈ names)
    (hlab : tt.IsLabelCol name h) : ¬ tt.IsContinuousCol name h := by
  intro hcont
  let i₀ : Fin tt.size := ⟨0, hsize⟩
  have h1 := hlab i₀
  have h2 := hcont i₀
  cases ht : tt.trait i₀ name h <;> simp [ht, TraitValue.label?, TraitValue.continuous?] at h1 h2

/-! ### Liability and expression of threshold traits

Following Wright (1934) and Falconer (1965), a threshold trait is expressed when its underlying
continuous liability reaches `θ`. The liability is latent: the theorems below take it as a
vector `l`, and connect it to a table through the hypothesis that the observed column is its
expression at `θ`. -/

section ThresholdBridge

variable {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

/-- Underlying liability and binary expression never covary negatively. -/
theorem Cov_liability_expressedAt_nonneg (θ : ℝ) (l : ι → ℝ) :
    0 ≤ Cov[l, fun i => TraitValue.expressedAt θ (l i)] := by
  set y := fun i => TraitValue.expressedAt θ (l i)
  have hcov : Cov[l, y] = 𝔼[fun i => (l i - θ) * (y i - 𝔼[y])] := by
    have := 𝔼_mul_sub_const l y θ 𝔼[y]
    linarith [show (𝔼[l] - θ) * (𝔼[y] - 𝔼[y]) = 0 by ring]
  rw [hcov]
  refine le_𝔼_of_forall_le fun i => ?_
  have hy0 : 0 ≤ 𝔼[y] := le_𝔼_of_forall_le fun j => TraitValue.expressedAt_nonneg θ (l j)
  have hy1 : 𝔼[y] ≤ 1 := 𝔼_le_of_forall_le fun j => TraitValue.expressedAt_le_one θ (l j)
  by_cases hi : θ ≤ l i
  · have h1 : y i = 1 := TraitValue.expressedAt_eq_one_of_le hi
    rw [h1]
    exact mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hy1)
  · have hlt : l i < θ := not_le.mp hi
    have h0 : y i = 0 := TraitValue.expressedAt_eq_zero_of_lt hlt
    rw [h0]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le) (by linarith)

/-- Whenever some members sit below the threshold and some at or above it, underlying liability
    and expressed binary phenotype covary strictly positively. -/
theorem Cov_liability_expressedAt_pos {θ : ℝ} {l : ι → ℝ}
    (hbelow : ∃ i, l i < θ) (habove : ∃ i, θ ≤ l i) :
    0 < Cov[l, fun i => TraitValue.expressedAt θ (l i)] := by
  set y := fun i => TraitValue.expressedAt θ (l i)
  obtain ⟨i₀, hi₀⟩ := hbelow
  obtain ⟨i₁, hi₁⟩ := habove
  have hy_pos : 0 < 𝔼[y] :=
    𝔼_pos_of_nonneg (fun j => TraitValue.expressedAt_nonneg θ (l j))
      ⟨i₁, by rw [show y i₁ = 1 from TraitValue.expressedAt_eq_one_of_le hi₁]; norm_num⟩
  have hy1 : 𝔼[y] ≤ 1 := 𝔼_le_of_forall_le fun j => TraitValue.expressedAt_le_one θ (l j)
  have hcov : Cov[l, y] = 𝔼[fun i => (l i - θ) * (y i - 𝔼[y])] := by
    have := 𝔼_mul_sub_const l y θ 𝔼[y]
    linarith [show (𝔼[l] - θ) * (𝔼[y] - 𝔼[y]) = 0 by ring]
  rw [hcov]
  refine 𝔼_pos_of_nonneg (fun i => ?_) ⟨i₀, ?_⟩
  · by_cases hi : θ ≤ l i
    · rw [show y i = 1 from TraitValue.expressedAt_eq_one_of_le hi]
      exact mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hy1)
    · have hlt := not_le.mp hi
      rw [show y i = 0 from TraitValue.expressedAt_eq_zero_of_lt hlt]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le) (by linarith)
  · rw [show y i₀ = 0 from TraitValue.expressedAt_eq_zero_of_lt hi₀]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hi₀) (by linarith)

/-- If a table's threshold column is the expression at `θ` of a latent liability `l`, and the
    column is polymorphic (some rows expressed, some not), then the liability and the observed
    column covary positively. -/
theorem TraitTable.Cov_liability_affectedCol_pos {names : Finset String}
    (tt : TraitTable names) [Nonempty (Fin tt.size)] (name : String) (h : name ∈ names)
    (hc : tt.IsThresholdCol name h) {θ : ℝ} {l : Fin tt.size → ℝ}
    (hl : ∀ i, tt.affectedCol name h hc i = TraitValue.expressedAt θ (l i))
    (h0 : ∃ i, tt.affectedCol name h hc i = 0) (h1 : ∃ i, tt.affectedCol name h hc i = 1) :
    0 < Cov[l, tt.affectedCol name h hc] := by
  have hcol : tt.affectedCol name h hc = fun i => TraitValue.expressedAt θ (l i) := funext hl
  rw [hcol]
  refine Cov_liability_expressedAt_pos ?_ ?_
  · obtain ⟨i, hi⟩ := h0
    refine ⟨i, not_le.mp fun hle => ?_⟩
    rw [hl, TraitValue.expressedAt_eq_one_of_le hle] at hi
    norm_num at hi
  · obtain ⟨i, hi⟩ := h1
    refine ⟨i, le_of_not_gt fun hlt => ?_⟩
    rw [hl, TraitValue.expressedAt_eq_zero_of_lt hlt] at hi
    norm_num at hi

end ThresholdBridge
