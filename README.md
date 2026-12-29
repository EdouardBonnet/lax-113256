# Constant-Factor Hardness of Treewidth and Related Parameters

This local Lax submission follows Édouard Bonnet’s manuscript. Theorem 1 gives the joint treedepth/cutwidth versus treewidth gap for every fixed real factor greater than 1 on simple cubic bipartite graphs. Corollary 2 gives gaps for 14 further objectives. Both statements use explicit polynomial-time reductions from 3-CNF with finite stack alphabets.

The sibling submission `lax-641446` owns Lemma 3, including the balance and bounded-total-weight conditions. Its proof uses the representative structure in OpenAI’s construction. [Lemma 3](../uniform-sparsest-cut-hardness/concepts/Lax641446/ReweightedInstances.lean) · [Lean proof](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/ReweightedInstances.lean) · [Certificate search and upstream proof status](../uniform-sparsest-cut-hardness/README.md)

## Proof status

The reductions from 3-CNF to [Theorem 1](proofs/Lax113256Proofs/WidthHardness.lean) and [Corollary 2](proofs/Lax113256Proofs/LayoutHardness.lean) are complete in Lean. See the [full dependency check](#local-validation) and [coverage of the two manuscripts](#progress-on-the-self-contained-proof).

The formal statements express hardness as polynomial-time gap reductions from 3-CNF satisfiability. They start with a list of clauses, each containing 3 signed variables. The general theorem that 3-SAT is NP-complete lies outside these statements.

The product soundness proof counts separated ordered pairs by fibers and transfers the bound through rounding to integer multiplicities. In the positive case, the Lean proof splits each box by the next coordinate, bounds the weight left inside each terminal box, and charges the ceiling error along a branch to vertex pairs. The product has at most $n^2(dW+1)$ edges, counting multiplicity. This bound passes to the cubic construction. For the cubic graph, majority rounding transfers expansion, and the sibling-cut hierarchy gives explicit cutwidth and treedepth witnesses. The negative treewidth bound uses the archive’s checked subcubic expansion theorem. The middle-cut and sum-of-prefix-cuts bounds give the bisection and arrangement estimates. [Coordinate hierarchy](proofs/Lax113256Proofs/CoordinateSplits.lean) · [Edge count](proofs/Lax113256Proofs/Rounding.lean) · [Treewidth input](https://github.com/EdouardBonnet/lax-920634/blob/4e1ce662f8ff75f2fa86d3a3973c871d3068c4c0/concepts/Lax920634/ExpansionTreewidth.lean)

The rounded-product matrix has a polynomial-time finite-alphabet Turing-machine writer. It parses length-prefixed rational capacities, finds the differing coordinate by base-$n$ division, scales the numerator and uses binary long division to compute the ceiling. The proof covers capacities of arbitrary bit length. [Matrix writer](proofs/Lax113256Proofs/RoundedWriter.lean) · [Rational parser](proofs/Lax113256Proofs/CapacityEncoding.lean) · [Binary division](proofs/Lax113256Proofs/BinaryDivision.lean)

For Lemma 5, the port replaces each numbered vertex of the archive’s explicit expander by an 8-cycle. Three matchings follow a cyclic shift, the archived port involution, and the identity. Two adjacent positions on every cycle remain degree-2 ports. The proof bounds expansion by charging partial cycles to their internal boundaries and full cycles to the archived graph. A polynomial-time machine reads its rotation table and writes the new graph’s complete adjacency matrix. Bonnet’s manuscript gives a different construction from cubic spectral expanders. [8-cycle proof](proofs/Lax113256Proofs/PortCycles.lean) · [Numbered gadgets](proofs/Lax113256Proofs/NumberedPorts.lean) · [Lean proof of Lemma 5](proofs/Lax113256Proofs/PortWriter.lean)

For Proposition 6, the leaf cuts bound the maximum multigraph degree. Substituting a tree on each copy doubles the original sibling contributions and adds at most $3\ell/2$ inside a copy of order $\ell$. In the converse direction the Lean proof charges moved vertices to internal expansion and assigns each lost external crossing to a distinct moved endpoint. [Hierarchy substitution](proofs/Lax113256Proofs/AssemblyTrees.lean) · [Majority rounding](proofs/Lax113256Proofs/AssemblyCuts.lean)

The cubic wiring has a finite-alphabet polynomial-time writer. It reads the multiplicity matrix, computes the needed number of ports, and colors the gadget by repeatedly adding vertices at even distance from a root. It numbers the left ports in increasing order. Consecutive intervals in each incidence row identify the slots used by parallel edges and the destination of every external edge. Unused slots are joined cyclically inside their copy. Lean proves that the result is simple, cubic and bipartite, that exactly $2m_{ij}$ edges join copies $i$ and $j$ for $i\ne j$, and that the output bits encode this graph and its threshold. [Graph and edge counts](proofs/Lax113256Proofs/PortWiring.lean) · [Incidence routing](proofs/Lax113256Proofs/IncidenceSlots.lean) · [Polynomial-time wiring](proofs/Lax113256Proofs/WiringWriter.lean)

### Lemma 3 and the upstream construction

Both [Theorem 1](proofs/Lax113256Proofs/WidthHardness.lean) and [Corollary 2](proofs/Lax113256Proofs/LayoutHardness.lean) use `ReweightedInstances.reduction`. Its proof passes through the representative gap and the score construction to [`analytic_experiments`](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/AnalyticExperiments.lean). This last proof constructs one family of experiments for all input formulas at each fixed gap. The same family has polynomial-time readers, a uniform bound on the comparison mass, and the required score bounds in the satisfiable and unsatisfiable cases.

For a fixed array of public program choices, the numerical comparisons depend only on the truth tables and the pattern of equal query names. The key step is to prove this for the weighted comparisons even when later choices depend on the history. That permits a finite table for each pattern and a polynomial-time algorithm for finding the relevant entry.

- [x] Prove both score bounds for the [formula family](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/FormulaSoundness.lean).
- [x] Compute the [systematic pencil](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/TowerComputedPencil.lean) mathematically and prove [polynomial size bounds](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/TowerFormulaSize.lean).
- [x] Read [parameters](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/TowerParameterWriters.lean), [clauses](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/FormulaClauseWriters.lean) and the [evaluation matrix](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/TowerValueWriters.lean) from encoded formulas in polynomial time.
- [x] Compute [polynomial fraction coefficients](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/DenseWriters.lean) and [ordered products](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/FractionArrays.lean) to a specified precision.
- [x] Compile a [pencil reader](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/TowerPencilWriters.lean) given a reader for the ordered equations. Compile [interpolation](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/ClauseTableWriters.lean) and [matrix labels](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/TowerSpanWriters.lean) given the corresponding entry readers.
- [x] Compute the [companion recurrences](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/CompanionStages.lean), [local fractions](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/ColumnWriters.lean) and [ordered equations](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/SystemWriters.lean). This gives a polynomial-time pencil reader for the address width of every encoded formula.
- [x] Verify [formula tests under an arbitrary numbering](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/NumberedTests.lean) and compute [matrix numbers and their inverses](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/SpanIndex.lean).
- [x] Assemble the [binary line sampler](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/LineSampler.lean) and [all non-line samplers](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/ExtraSampler.lean) on one field layout. Retain those machines when [choosing the score parameters](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/OrdinaryFamily.lean).
- [x] Enumerate [independent program arrays](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/ProgramBank.lean) and compute [the truth tables and equality of names](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/ProgramPatterns.lean) in polynomial time. [CommonMenu](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/CommonMenu.lean) identifies modes across formulas while preserving all vertical targets.
- [x] Recover [ordinary and forced histories](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/ConditionalHistory.lean) by averaging the public array. For arrays with the same pattern, [couple their histories](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/WorldCoupling.lean) and prove equality of [scores and projections](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/LinkedScores.lean) and [marked cells](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/LinkedMarks.lean) on corresponding assignments.
- [x] Given agreement of the conditional integrals, construct [one finite measure per pattern](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/FiniteLaws.lean). [ComparisonTransfer](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/ComparisonTransfer.lean) transfers the verified bounds to replacement tables with the same integrals on bounded measurable tests.
- [x] [Split the weighted comparisons](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/SplitPrices.lean) over the public choices and [identify their integrals](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/MatchedPrices.lean) with the average of the pattern measures.
- [x] [Combine the history and refresh readers](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/AnalyticExperiments.lean) and transfer the estimates to prove `analytic_experiments`.

### Progress on the self-contained proof

**No mathematical step remains open in the reductions from 3-CNF to the two hardness gaps.** This includes the construction used for Lemma 3 and the expander results used in the cubic replacement. All 28 statements in this project and all 742 in the sparsest-cut project have matching proofs. The dependency graph for Theorem 1 contains 240 distinct registered statements, including 6 from the expander library. Corollary 2 uses 246, including 5 from that library. These counts include the conclusions. The [combined check](#local-validation) tests the actual Lean proof terms.

The historical percentages below describe passages of the available manuscripts that contained an open construction. The manuscripts abbreviate algorithmic details, and the formalization uses alternative constructions for the pencil and the expander. A fully expanded, self-contained prose proof has no fixed word count here. The earlier percentages therefore cannot measure the fraction of that longer proof remaining. Completion can be checked directly by following every dependency of the stated results.

| Proof text | Prose words | Words still affected | Scope of the formalization |
|---|---:|---:|---|
| [Sparsest cut §1](../uniform-sparsest-cut-hardness/paper/sections/00-introduction.tex), objective, statement and conventions | 287 | 0 | Main theorem depends on the constructions below |
| [§2](../uniform-sparsest-cut-hardness/paper/sections/01-pencil.tex), pencil | 3,387 | 0 | The alternative algorithm covers the reduction at the formula address width |
| [§3](../uniform-sparsest-cut-hardness/paper/sections/02-bit-tests.tex), bit tests | 3,704 | 0 | The calibrated family includes the full list of test samplers |
| [§4](../uniform-sparsest-cut-hardness/paper/sections/03-events.tex), primitive events | 1,404 | 0 | Samplers depend on §3 |
| [§5](../uniform-sparsest-cut-hardness/paper/sections/04-entropy.tex), rare conjunctions | 1,548 | 0 | |
| [§6](../uniform-sparsest-cut-hardness/paper/sections/05-scores.tex), scores | 2,864 | 0 | Lines 325–595, weighted stage comparisons |
| [§7](../uniform-sparsest-cut-hardness/paper/sections/06-paths.tex), paths | 2,363 | 0 | Lines 607–622 and 639–685, equality of weighted integrals for each pattern |
| [§8](../uniform-sparsest-cut-hardness/paper/sections/07-finite-graph.tex), graph | 1,779 | 0 | Lines 94–207 and 364–380, rational tables and polynomial running time |
| [Width and layouts](paper/main.tex), statements and proof | 2,992 | 0 | Lemma 3 depends on the sparsest-cut construction |

| Sparsest-cut commit | Affected words | Share of manuscript text | Change |
|---|---:|---:|---|
| `5e0c47e` | 3,750 | 18.4% | Baseline |
| `a33adc9` | 2,793 | 13.7% | Proved the pencil time bound at the formula address width, covering §2 lines 620–775 for this reduction |
| `7acc84d` | 2,574 | 12.7% | Proved the common polynomial-time test family, covering §3 lines 456–485 and 825–835 |
| `fac1625` | 2,360 | 11.6% | Proved the uniform seed construction and computation of predicates and name equalities, covering §7 lines 595–605 and 623–637 |
| `99631b0` | 0 | 0% | Proved the exact integral identity and supplied the joint polynomial-time construction for §§6–8 |

The pencil result concerns the reduction at the formula address width. The original Laurent-series implementation for arbitrary standalone dimensions is outside that claim.

For reproducibility, the baseline uses this project's `5e6948c` and the sparsest-cut project's `5e0c47e`. Use the first field of `texcount -brief -` on each source excerpt, joining disjoint ranges with a newline. Count lines 1–33 and 196–219 of the sparsest-cut introduction, all of §§2–8, and lines 81–85, 91–96 and 152–520 of the width paper. This excludes historical discussion, repeated outlines, formulas, headings, captions and the evolving Lax supplement. The affected ranges are a manual classification by construction. They are independent of the number of auxiliary Lean lemmas or LaTeX annotations.

### Width and layout proofs

For Corollary 2, Lean proves the estimates for branchwidth, carving-width, minimum bisection, minimum linear arrangement, and both versions of rank-width, mim-width, sim-width, and boolean-width. In a cubic graph, choosing an edge excludes at most 24 crossing edges, yielding a matching induced in the full graph. Its endpoints give an identity submatrix and distinguish all unions of subsets of its neighborhoods. For branchwidth, assigning each edge to an endpoint lifts the positive hierarchy, and selecting one incident edge per vertex gives the balanced edge cut for the lower bound. For clique-width and linear clique-width, a low-cutwidth order yields an explicit linear expression with at most $b+2$ labels. In a balanced subexpression, the endpoints of the induced matching must carry distinct labels. Together these proofs cover all 14 objectives. [Clique-width expressions and estimates](proofs/Lax113256Proofs/CliqueLayouts.lean) · [Building a linear expression](proofs/Lax113256Proofs/LinearExpressions.lean) · [Neighborhoods outside a subexpression](proofs/Lax113256Proofs/ExpressionCuts.lean) [Edge branch decompositions](proofs/Lax113256Proofs/EdgeBranches.lean) · [Carving decompositions](proofs/Lax113256Proofs/Carving.lean) · [Induced matchings](proofs/Lax113256Proofs/CutMatchings.lean) · [Width estimates](proofs/Lax113256Proofs/CutLayouts.lean)

The binary threshold transformation has a finite-alphabet polynomial-time machine. It reads the order, copies the adjacency matrix, and writes the new threshold using a carry bounded by the order or 1. [Threshold writer](proofs/Lax113256Proofs/LayoutThreshold.lean) · [Binary arithmetic](proofs/Lax113256Proofs/ThresholdArithmetic.lean)

## Local validation

Place this directory beside `uniform-sparsest-cut-hardness`. From this directory run

```sh
(cd ../uniform-sparsest-cut-hardness && lax build . --replay)
lax build . --nonstrict --replay
verification/check.sh
```

The first 2 commands replay the Lax submissions. The local path to the sparsest-cut project requires `--nonstrict` here. Archive submission of the width result requires the registered commit of the sparsest-cut project in both Lake files.

Lax separates statement declarations from their proofs. To check the entire argument in one Lean environment, [the script](verification/check.sh) also builds the necessary proof modules from the pinned expander package. [Link.lean](verification/Link.lean) follows the proof references and replaces each use of a Lax statement with its checked proof under a fresh name. Lean checks each resulting theorem against its original type. [Whole.lean](verification/Whole.lean) prints the axioms of both hardness results, uniform sparsest-cut hardness, Lemma 3 and the experiment construction. The check fails if any axiom beyond `propext`, `Classical.choice` and `Quot.sound` remains.

The script then runs `leanchecker` on the assembled module and the compiled expander proofs. The assembled theorems are available in `proofs/.lake/build/verification/Whole.olean` under the namespace `Assembled`.
