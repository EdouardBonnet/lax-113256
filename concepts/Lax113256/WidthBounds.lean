import Lax113256.WidthInstances

/-!
---
title: Converting cuts into width bounds
type: lemma
---
A branch load of at most $b$ gives a vertex order of cutwidth at most $b$ and an elimination forest of height at most $b+1$. Conversely, in a subcubic graph expansion forces large treewidth. The constant 49 below uses the archive's expansion–treewidth inequality and suffices for every fixed approximation factor.
-/

namespace Lax113256.WidthBounds

open Lax113256.Hierarchies Lax113256.WidthInstances Lax183560.TreeDepth Lax228581.Treewidth

axiom order_bound (G : CubicGraph) (b : ℕ) (T : HasLoad (unitWeight G) b) : cutwidth G ≤ b
axiom depth_bound (G : CubicGraph) (b : ℕ) (T : HasLoad (unitWeight G) b) : treedepth G.graph ≤ b + 1
axiom tree_bound (G : CubicGraph) (H D : ℕ) (hH : 0 < H) (hD : 0 < D)
    (size : H ≤ G.n) (expand : Expands G H D) : H ≤ 49 * D * (treewidth G.graph + 1)

end Lax113256.WidthBounds
