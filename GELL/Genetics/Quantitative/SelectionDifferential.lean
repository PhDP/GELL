module

public import GELL.Mathematics.PopStatistics

@[expose] public section

/-!
# Selection differential

The phenotypic selection differential `S = Cov[w, φ] / E[w]`, measuring the within-generation
shift in mean phenotype due to selection.
-/

variable {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

/-- The (phenotypic) selection differential: the covariance between fitness and phenotype,
    normalized by mean fitness. Returns `0` when `E[w] = 0`, that is, when the population leaves
    no descendants (Lean's `1 / 0 = 0`; a junk value). -/
noncomputable def selectionDifferential (w φ : ι → ℝ) : ℝ :=
  (1 / 𝔼[w]) * Cov[w, φ]
