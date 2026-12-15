# UCVRP-Lean

Lean 4 proofs for *A 2.3695-Approximation for Unsplittable Capacitated Vehicle Routing*.

The main result is [UC.Space.approximation](UCVRP/Output.lean). For each finite metric instance the proof establishes the existence of two feasible route families satisfying the two cost bounds. For **every** such pair, the cheaper family is feasible and costs at most

$$
  \frac{51-\sqrt{1353}}{6}\, c(Q)
$$

for **every** feasible comparison family Q. In particular, Q may be optimal. The constant is an exact real expression. The two candidates are quantified before Q.

## Reproduce the check

Install Lean through elan and use a shell with Git and Bash. In a fresh copy of the project run

```sh
lake exe cache get
bash verify.sh
```

Lake reads the toolchain and the committed dependency lock file. The first invocation needs network access for dependency sources and cached mathlib artifacts. Lean 4.19.0 and mathlib v4.19.0 (commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`) are pinned. To run the Lean checks separately, use

```sh
lake build UCVRP
lake env lean -DwarningAsError=true Audit.lean
```

[verification.log](verification.log) records a clean project build and the axiom audit. For that build, Lake used local paths to the pinned dependencies and their binary caches via its `--packages` option. Leave `UCVRP_PACKAGES` unset for an ordinary build. There are no compiled project files in the distribution.

The script scans the proof sources for placeholders, axiom declarations and unsafe proof shortcuts. [Audit.lean](Audit.lean) prints theorem signatures and the axiom reports for 21 declarations. It also traverses the transitive dependencies of all declarations imported from modules under `UCVRP`, including private helpers. It fails on an empty audit or any axiom outside `propext`, `Classical.choice` and `Quot.sound`. The recorded build covered 381 declarations. These standard principles and the Lean kernel are part of the trust base. The audit cannot decide whether an informal claim has been encoded faithfully.

## Reading the proof

| Manuscript | Declaration | Files |
| --- | --- | --- |
| Lemma 2 | `UC.Space.lemma2_routes` | [Estimates](UCVRP/Estimates.lean), [Split](UCVRP/Split.lean), [Arms](UCVRP/Arms.lean), [Tiles](UCVRP/Tiles.lean) |
| Lemma 3 | `UC.Space.lemma3_max` | [Estimates](UCVRP/Estimates.lean), [Copies](UCVRP/Copies.lean), [Forest](UCVRP/Forest.lean), [Minimum](UCVRP/Minimum.lean) |
| Lemma 5 | `UC.Space.lemma5_max` | [Estimates](UCVRP/Estimates.lean), [Ledger](UCVRP/Ledger.lean), [Match](UCVRP/Match.lean) |
| Proposition 6 | `UC.proposition6_max` | [Estimates](UCVRP/Estimates.lean), [Proposition](UCVRP/Proposition.lean), [Route](UCVRP/Route.lean), [Groups](UCVRP/Groups.lean), [Local](UCVRP/Local.lean) |
| Theorem 1, approximation guarantee | `UC.Space.approximation`, `UC.Space.routeGuarantee` | [Output](UCVRP/Output.lean), [Routes](UCVRP/Routes.lean), [Main](UCVRP/Main.lean) |

[Prices](UCVRP/Prices.lean) defines the parameters, prices and marker savings. [Walk](UCVRP/Walk.lean) defines the metric and route costs. The main chain uses homogeneous inequalities and inductive representations. [Estimates](UCVRP/Estimates.lean) gives the corresponding statements with explicit route lists and maxima. Both formulations are checked.

## Inputs and scope

- The location type is finite. Distances are nonnegative, symmetric, zero on the diagonal and satisfy the triangle inequality. Distinct locations may have distance zero. The depot is `G.o`. The list of customer identifiers has no repetitions.
- Demand takes values in [0,1]. To embed the paper's input, set the demand of unused locations, including the depot, to zero. Capacity is one. Each route is an ordered customer list with implicit depot connections. Feasibility means that the concatenated lists permute the given customers and every route respects capacity. Empty routes contribute zero.
- The project proves the existence of the two forest minima and the matching maximum. There is no optimization oracle hypothesis in the main theorem. The predicate `Candidates` specifies valid families and their cost bounds. The existence proof derives them from the splitting, forest and matching lemmas. The predicate does not prescribe tie breaking or an execution trace.
- The formalization covers the mathematical approximation argument in paired-forest coordinates. The translation from the two raw multigraphs, executable optimization subroutines, deterministic polynomial running time and bit complexity are outside its scope. Sections 6 and 7 of the manuscript are also outside its scope. See [Correspondence.md](Correspondence.md) for the representation and the differences between proofs.

## AI assistance and provenance

AI tools contributed to the algorithm and proofs. Codex (OpenAI) developed the Lean sources and ran the build and audit. The human author has reviewed the overall strategy and has not personally verified every detail. Readers should check the definitions and the correspondence with the mathematical problem as well as running the kernel checks.
