module

public import Mathlib.Data.Finset.Basic
public import GELL.TraitValue

@[expose] public section

/-!
# Individual trait records

An individual's trait record maps a finite set of trait names to `TraitValue` entries.
-/

/-- What one individual carries: a mapping between a finite set of `names` (the traits) and
    the value each one takes. -/
def Traits (names : Finset String) := {s // s ∈ names} → TraitValue

/-- Build a record in which every trait is continuous, from plain real values. -/
def Traits.ofReal {names : Finset String} (f : {s // s ∈ names} → ℝ) : Traits names :=
  fun s => .continuous (f s)
