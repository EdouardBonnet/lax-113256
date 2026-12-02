import Lax113256.LayoutParameters

/-!
---
title: Comparing layout objectives with cuts
type: lemma
---
A vertex order of small cutwidth bounds the layout costs in the positive case. In the negative case, a lower bound on every cut forces a large middle cut and a large sum of prefix cuts. The latter cost scales with the order of the graph. For branch and label widths one uses balanced cuts, induced matchings in a subcubic graph, and the comparison of rank-width and clique-width.
-/

namespace Lax113256.LayoutBounds

open Lax113256.Hierarchies Lax113256.WidthInstances Lax113256.LayoutParameters

def scale (P : Parameter) (G : CubicGraph) : ℕ :=
  match P with
  | .minimumLinearArrangement => max 1 G.n
  | _ => 1

structure Estimates (P : Parameter) : Prop where
  upper : ∀ (G : CubicGraph) (b : ℕ), HasLoad (unitWeight G) b →
    P.value G ≤ (scale P G : ℝ)*(b+2)
  lower : ∀ (G : CubicGraph) (H D : ℕ), 2 ≤ G.n → 0 < H → 0 < D → H ≤ G.n → Expands G H D →
    (H:ℝ)*scale P G ≤ 1000*D*(P.value G+scale P G)

axiom rank_and_matchings : Estimates .rankWidth ∧ Estimates .linearRankWidth ∧
    Estimates .mimWidth ∧ Estimates .linearMimWidth ∧ Estimates .simWidth ∧ Estimates .linearSimWidth

axiom boolean_widths : Estimates .booleanWidth ∧ Estimates .linearBooleanWidth

axiom carving : Estimates .carvingWidth
axiom middle_cut : Estimates .minimumBisection
axiom sum_of_cuts : Estimates .minimumLinearArrangement

/-- The edge branch decomposition and the two clique-width expression comparisons. -/
axiom edge_and_label_widths : Estimates .branchwidth ∧ Estimates .cliqueWidth ∧ Estimates .linearCliqueWidth

/-- The decomposition and label comparisons for the other 12 objectives. -/
axiom decomposition_widths (P : Parameter) (hb : P ≠ .minimumBisection)
    (ha : P ≠ .minimumLinearArrangement) : Estimates P

end Lax113256.LayoutBounds
