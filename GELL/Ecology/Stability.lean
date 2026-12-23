module

public import GELL.Ecology.Births.Regulation
public import GELL.Ecology.Stability.Generated
public import GELL.Ecology.Stability.Ladder
public import GELL.Ecology.Stability.Matrix
public import GELL.Ecology.Stability.Native
public import GELL.Ecology.Stability.Pools

@[expose] public section

/-!
# Diversity and stability

May (1972) asked whether a large complex system will be stable. His community matrices have fixed
interaction strengths: species respond to each other as mechanical parts, and every new species
adds interactions to everyone it meets. These modules ask the question of an ecosystem of
individuals, rung by rung, adding one feature of real ecosystems at a time.

**Stability of what.** The stability studied here is that of the traits of the individuals alive,
and of the pools they share. Individuals are born and die while they respond to each other, but
who lives and who is born does not respond. The stability of the number of individuals, which is
what May's matrices are about, is another question, asked in `GELL.Ecology.Births.Regulation` of
ecosystems that generate their births. Species of individuals that are all alike cannot regulate
their numbers, whatever their interactions (`Genesis.speciesSize_ne`). Individuals that differ can,
however many they are and of however many species (`Genesis.generationSize_contest`).

**Native stability.** A perturbation changes the history of an ecosystem up to some time, by any
amount. After it, development produces the rest (`Ecosystem.exists_continues`). Stability is
whether the continuations of two histories converge, among those alive. The sensitivity `a t i j`
of individual `i` to individual `j` is how much `i`'s developed state at time `t` responds to
`j`'s (`Trajectory.HasSensitivityOn`, in `GELL.Mathematics.Delay`). When the sensitivities
contract positive weights at rate `r ≤ 1`, a perturbation never grows and fades by `r` per memory
span (`Trajectory.dist_le_of_hasSensitivityOn`), and when `r < 1` it is forgotten
(`Trajectory.eventually_dist_le_of_hasSensitivityOn`). When they have an eigenvector with an
eigenvalue of magnitude `1` or more, of either sign, a perturbation never fades
(`Trajectory.le_dist_linearResponse_of_one_le_abs`). Development produces such sensitivities:
traits that respond, with a delay, to the traits of the others alive give each individual a
sensitivity set by its genome, the drivers it draws and who is alive
(`Ecosystem.hasSensitivityOn_responseToOthers`). Individuals that are not born or are dead do
not count.

**The ladder.** The algebra of each rung is in `GELL.Ecology.Stability.Ladder`, and the
development that produces it in `GELL.Ecology.Stability.Native` and, for the last one, in
`GELL.Ecology.Stability.Pools`.
* *Level 0: identical individuals, one trait, no variance, short memory.* Perturbations change at
  rate `|κ|` times the number of others alive, exactly (`identicalSensitivity_eigen`,
  `Ecosystem.exists_dist_eq_sumResponse`), and, once it reaches `1`, two continuations never
  converge, whatever the sign of the response (`Ecosystem.exists_not_converging_sumResponse`).
  More individuals alive, of any species, destabilize: May's result, for traits.
* *Level 1: budgets.* Individuals that divide a finite response among the others alive forget at
  rate `|κ|` whatever their number (`identicalSensitivity_budget`,
  `Ecosystem.contracts_toMean`). Dividing a budget is a higher-order interaction: how `i`
  responds to `j` depends on who else is present.
* *Level 2: genome diversity.* With sensitivities `s i` and effects `e j`, perturbations fade at
  rate `r` when `∑ j, s j e j / (r + s j e j) ≤ 1` (`sensitivityEffect_contracts`), a sharp
  threshold (`sensitivityEffect_eigen`). For a given mean of `s e`, identical individuals are the
  least stable (`sensitivityEffect_contracts_of_mean`), and in developed ecosystems genome
  diversity in sensitivity is stabilizing (`Ecosystem.contracts_of_mean`). A covariance between
  sensitivity and effect raises the mean of `s e`, and destabilizes.
* *Level 3: environmental variance.* When sensitivities respond to the driver each individual
  draws (`ResponseRule.sensitivity`), variance in the draws never destabilizes with concave
  plasticity (`concavePlasticity_contracts_of_concaveOn`,
  `Ecosystem.OnlyAlive.contracts_of_concaveOn`), as with linear plasticity
  (`linearPlasticity_contracts`), and can with convex plasticity
  (`Ecosystem.exists_not_converging_of_convexPlasticity`). For ecosystem aggregates, individual
  draws are averaged out by more individuals, and shared ones are not (`variance_sum_drivers`).
* *Level 4: life histories.* A longer memory slows recovery without moving the threshold
  (`Trajectory.dist_le_of_hasSensitivityOn`, per memory span `τ`). Births and deaths change the
  sensitivities through time: only the partners alive count (`Ecosystem.partnersAlive`). In
  ecosystems that generate their births, perturbations are forgotten while individuals are born
  and die, however many are born when each responds to the mean of the others
  (`Genesis.eventually_dist_le_toMean`, in `GELL.Ecology.Stability.Generated`). Classes that do
  not respond to each other partition interactions, and stabilize (`compartment_contracts`,
  `Ecosystem.responseSensitivity_within`).
* *Level 5: more traits.* Traits that each respond to all the traits of the others add response
  channels, as individuals do (`channelSensitivity_eigen`,
  `Ecosystem.responseSensitivity_channels`). Traits that individuals must share to interact refine
  compartments, and stabilize (`card_class_le_of_refines`).
* *Level 6: pools.* Through a shared pool, impacts add up: the gain of the loop is `∑ j, k j c j`
  over the individuals alive, relative to the losses of the pool (`poolSensitivity_eigen`,
  `Ecosystem.poolLoop_of_sensitivity`), and a gain below `1` is forgotten
  (`Ecosystem.tendsto_levelsAlong_sub`). It grows with the number of individuals when the losses do
  not. But those who take from a pool speed its return, and individuals that each respond by less
  than what they take are stable in any number and of any diversity
  (`Ecosystem.poolLoop_of_uptake`).

**Species-level views** (`GELL.Ecology.Stability.Matrix`). A community matrix is stable when every
solution of `x' = J x` tends to `0` (`CommunityMatrix.isStable_iff_tendsto`); that an ecosystem
follows such an equation is an assumption, not a result. With fixed interactions among `S`
species, the community matrix has the eigenvalues `σ (S - 1) - d` and `-d - σ`
(`CommunityMatrix.eigenvalue_fixedStrength`, `CommunityMatrix.isStable_fixedStrength_iff`):
cooperation is destabilized by diversity and competition weaker than self-regulation is not.
When each species divides a budget, diversity never destabilizes
(`CommunityMatrix.isStable_splitStrength_iff`). When development regulates its own species by
`d` and allocates a budget `b < d` to the others, the community matrix built from the
individuals, diagonal included, is stable for every number of species (Gershgorin;
`Ecosystem.isStable_communityMatrix_of_hasBudget`), and stays so when its rows are scaled by
abundances (`CommunityMatrix.isStable_rowScaled`; Gibbs et al. 2018).

**Aggregates.** In realizations whose lives are drawn independently, the variance of an aggregate
with per-capita contributions between `0` and `M` is at most `M` times its mean
(`Community.variance_expectedTotal_realize_le`, in `GELL.Ecology.Realization`; Doak et al. 1998).

## References

* Doak, D. F. et al. (1998). The statistical inevitability of stability-diversity relationships in
  community ecology. *Am. Nat.* 151, 264–276.
* Gibbs, T., Grilli, J., Rogers, T. & Allesina, S. (2018). Effect of population abundances on the
  stability of large random ecosystems. *Phys. Rev. E* 98, 022410.
* May, R. M. (1972). Will a large complex system be stable? *Nature* 238, 413–414.
-/
