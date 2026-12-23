module

public import GELL.Traits

@[expose] public section

/-!
# Trait tables

Rows of individuals (or species, allele copies, ...) with a value for every trait, and typed
readers that extract numerical columns. Selection on the columns of a table is in
`GELL.Genetics.TableSelection`.
-/

/-- A table of rows (individuals, species, allele copies, ...), each carrying a value for
    every trait in `names`. -/
structure TraitTable (names : Finset String) where
  /-- The number of rows. -/
  size : ℕ
  /-- The traits of each row. -/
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

/-! ### The four kinds -/

/-- Trait `name` is continuous in every row. This is the hypothesis that lets a continuous
    trait enter a formula directly; counts, threshold expression, and coded categories enter
    through `meristicCol`, `affectedCol`, and `indicatorCol`. -/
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

/-- On a continuous column, what the row stores is exactly the constructor applied to what
    the column reads back. -/
theorem TraitTable.trait_eq_continuous {names : Finset String} (tt : TraitTable names)
    (name : String) (h : name ∈ names) (hc : tt.IsContinuousCol name h) (i : Fin tt.size) :
    tt.trait i name h = .continuous (tt.continuousCol name h hc i) :=
  TraitValue.eq_continuous_of_continuous? (tt.read_colBy name h TraitValue.continuous? hc i)

/-- A categorical column cannot be read as continuous: categories never become numbers without
    an explicit coding (`TraitTable.indicatorCol`). -/
theorem TraitTable.not_isContinuousCol_of_isCategoricalCol {names : Finset String}
    (tt : TraitTable names) (hsize : 0 < tt.size) (name : String) (h : name ∈ names)
    (hcat : tt.IsCategoricalCol name h) : ¬ tt.IsContinuousCol name h := by
  intro hcont
  let i₀ : Fin tt.size := ⟨0, hsize⟩
  have h1 := hcat i₀
  have h2 := hcont i₀
  cases ht : tt.trait i₀ name h <;>
    simp [ht, TraitValue.categorical?, TraitValue.continuous?] at h1 h2
