import GELL

/-!
# Dependency graph of the main results

Prints the graph behind Figure 1 of the paper, extracted from the compiled library:

* for each derivation, the formulas its statement relates and the hypotheses it takes;
* for each derivation and key lemma, the key lemmas its proof uses, following helper lemmas
  until it reaches another key lemma.

Run from the project folder with `lake env lean scripts/DependencyGraph.lean`.
-/

open Lean Meta Elab Command

/-- The formulas: one `noncomputable def` per classical result. -/
def formulas : List Name :=
  [``priceTheorem, ``robertsonTheorem, ``robertsonTheorem_multi, ``fishersFundamentalTheorem,
    ``breedersEquation, ``geneSelection, ``diploidGeneSelection]

/-- The theorems that relate one formula to another (plus the paper's key audit results). -/
def derivations : List Name :=
  [``priceTheorem_derivation,
    ``priceTheorem_derivation_needs_hW,
    ``robertsonTheorem_derivation_general, ``robertsonTheorem_derivation,
    ``robertsonTheorem_with_envChange, ``Cov_linearSelection_breedingResidual,
    ``robertsonTheorem_of_mendelian, ``robertsonTheorem_multi_of_mendelian,
    ``priceTheorem_gameteShare,
    ``realized_gametes_price_robertson,
    ``fishersFundamentalTheorem_derivation, ``fishersFundamentalTheorem_with_envChange,
    ``breedersEquation_derivation, ``robertsonTheorem_eq_breedersEquation_iff,
    ``breedersEquation_of_linearFitness,
    ``geneSelection_derivation, ``diploidGeneSelection_derivation,
    ``diploidGeneSelection_of_mendelian]

/-- Lemmas shared between derivations. -/
def keyLemmas : List Name :=
  [``𝔼_breedingResidual, ``𝔼_generalMultiBreedingResidual,
    ``Cov_breedingResidual_breedingValue, ``Cov_self_breedingValue,
    ``Cov_breedingValue_eq_heritability_mul_add, ``mendelianTransmission_eq,
    ``multiMendelianTransmission_eq,
    ``mendelianMean_indicator, ``allelic_cov_eq_freq_mul_averageExcess,
    ``diploid_cov_eq_freq_mul_averageExcess]

/-- Whether `n` was declared in a GELL module. -/
def isGELL (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => (env.header.moduleNames[idx.toNat]!).getRoot == `GELL
  | none => false

/-- The nodes in `stop` that `n` uses, following other GELL constants transitively. -/
partial def reached (env : Environment) (stop : NameSet) (n : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut found : NameSet := {}
  let mut todo : List Name := match env.find? n with
    | some ci => ci.getUsedConstantsAsSet.toList
    | none => []
  while !todo.isEmpty do
    match todo with
    | [] => pure ()
    | c :: rest =>
      todo := rest
      if seen.contains c then continue
      seen := seen.insert c
      if stop.contains c then
        found := found.insert c
      else if isGELL env c then
        if let some ci := env.find? c then
          todo := ci.getUsedConstantsAsSet.toList ++ todo
  return found

elab "#dependency_graph" : command => do
  let env ← getEnv
  let stop := NameSet.empty.insertMany (formulas ++ keyLemmas)
  for d in derivations do
    let some ci := env.find? d | throwError "unknown constant {d}"
    let relates := formulas.filter fun f => ci.type.getUsedConstantsAsSet.contains f
    let hyps ← liftTermElabM <| forallTelescope ci.type fun xs _ => do
      let mut out : Array String := #[]
      for x in xs do
        let decl ← x.fvarId!.getDecl
        if decl.binderInfo != .instImplicit && (← isProp decl.type) then
          out := out.push s!"{decl.userName} : {← ppExpr decl.type}"
      return out
    let uses := (reached env stop d).toList.filter keyLemmas.contains
    logInfo m!"{d}\n  relates: {relates}\n  hypotheses: {hyps.toList}\n  uses: {uses}"
  for k in keyLemmas do
    let uses := (reached env stop k).toList.filter fun c => keyLemmas.contains c && c != k
    logInfo m!"{k}\n  uses: {uses}"

#dependency_graph
