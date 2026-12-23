module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Multiset.Basic

@[expose] public section

/-!
# Environment

The environment of an individual: what it experiences at one time, the environment `E` of
`P = G + E`. It holds the drivers the individual experiences (temperature, precipitation, ...), the
level of each pool (resources, soil nutrients, ...), and the census of the other individuals, each
with its species, its probability of being alive and its trait vector (`Census`). A genome develops
into a life history by reading the environment the individual meets at each age
(`LifeHistoryProgram`); an ecosystem gives each of its individuals its environment
(`Ecosystem.environment`).

Individuals perceive the species, probability of being alive and traits of the others, not who
they are (kin, partners).
-/

/-- A census: individuals, each with its species, its probability of being alive and its trait
    vector. -/
abbrev Census (S D : Type*) := Multiset (S × ℝ × (D → ℝ))

/-- The environment of an individual at one time: the drivers it draws, the pools, and the census of
    the other individuals. -/
structure Environment (S K P D : Type*) where
  /-- The drivers the individual experiences. -/
  drivers : K → ℝ
  /-- The level of each pool. -/
  pools : P → ℝ
  /-- The other individuals. -/
  others : Census S D
