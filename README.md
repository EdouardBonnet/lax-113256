# Constant-Factor Hardness of Treewidth and Related Parameters

This local Lax submission follows Édouard Bonnet’s manuscript. Theorem 1 gives the joint treedepth/cutwidth versus treewidth gap for every fixed real factor greater than 1 on simple cubic bipartite graphs. Corollary 2 gives gaps for 14 further objectives. Both statements use explicit polynomial-time reductions from 3-CNF with finite stack alphabets.

The sibling submission `lax-641446` owns Lemma 3, including the balance and bounded-total-weight conditions. Its proof uses the representative structure in OpenAI’s construction. [Lemma 3](../uniform-sparsest-cut-hardness/concepts/Lax641446/ReweightedInstances.lean) · [Lean proof](../uniform-sparsest-cut-hardness/proofs/Lax641446Proofs/ReweightedInstances.lean) · [Certificate search and upstream proof status](../uniform-sparsest-cut-hardness/README.md)

## Proof status

The product soundness proof counts separated ordered pairs by fibers and transfers the bound through rounding to integer multiplicities. In the positive case, the Lean proof splits each box by the next coordinate, bounds the weight left inside each terminal box, and charges the ceiling error along a branch to vertex pairs. The product has at most $n^2(dW+1)$ edges, counting multiplicity. This bound passes to the cubic construction. For the cubic graph, majority rounding transfers expansion, and the sibling-cut hierarchy gives explicit cutwidth and treedepth witnesses. The negative treewidth bound uses the archive’s checked subcubic expansion theorem. The middle-cut and sum-of-prefix-cuts bounds give the bisection and arrangement estimates. [Coordinate hierarchy](proofs/Lax113256Proofs/CoordinateSplits.lean) · [Edge count](proofs/Lax113256Proofs/Rounding.lean) · [Treewidth input](https://github.com/EdouardBonnet/lax-920634/blob/4e1ce662f8ff75f2fa86d3a3973c871d3068c4c0/concepts/Lax920634/ExpansionTreewidth.lean)

Theorem 1 has the following open dependencies in addition to the upstream score-test and rational-compilation construction.

- `RoundedPower.writer` is the bit-complexity proof for writing the explicit rounded product matrix. The code numbers tuples in base $n$, computes multiplicities, and composes the product writer with the base reduction. [Product construction](concepts/Lax113256/RoundedPower.lean) · [Composition proof](proofs/Lax113256Proofs/RoundedPower.lean)
- `PortExpanders.family` supplies the polynomial family of bipartite expanders with paired degree-2 ports from Lemma 5.
- `CubicAssembly.construct` implements the port wiring, the lifted positive hierarchy, and the local counts on edges and moved vertices used in Proposition 6.

For Corollary 2, Lean proves the estimates for branchwidth, carving-width, minimum bisection, minimum linear arrangement, and both versions of rank-width, mim-width, sim-width, and boolean-width. In a cubic graph, choosing an edge excludes at most 24 crossing edges, yielding a matching induced in the full graph. Its endpoints give an identity submatrix and distinguish all unions of subsets of its neighborhoods. For branchwidth, assigning each edge to an endpoint lifts the positive hierarchy, and selecting one incident edge per vertex gives the balanced edge cut for the lower bound. The remaining comparisons are clique-width and linear clique-width in `LayoutBounds.label_widths`. [Edge branch decompositions](proofs/Lax113256Proofs/EdgeBranches.lean) · [Carving decompositions](proofs/Lax113256Proofs/Carving.lean) · [Induced matchings](proofs/Lax113256Proofs/CutMatchings.lean) · [Width estimates](proofs/Lax113256Proofs/CutLayouts.lean)

The binary threshold transformation has a finite-alphabet polynomial-time machine. It reads the order, copies the adjacency matrix, and writes the new threshold using a carry bounded by the order or 1. [Threshold writer](proofs/Lax113256Proofs/LayoutThreshold.lean) · [Binary arithmetic](proofs/Lax113256Proofs/ThresholdArithmetic.lean)

## Local validation

Place this directory beside `uniform-sparsest-cut-hardness`. Run `lax build . --replay` in the sparsest-cut directory, then `lax build . --nonstrict --replay` here. The local path requirement connects these drafts. Archive submission of the width result requires the registered commit of the sparsest-cut port in both Lake files.
