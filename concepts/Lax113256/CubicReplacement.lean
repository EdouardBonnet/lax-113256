import Lax113256.CartesianPower
import Lax113256.WidthInstances

/-!
---
title: Replacement by cubic bipartite gadgets
type: proposition
---
Replace each multigraph vertex by an equal-sized bipartite expander. Two ports for each incidence preserve the bipartition and separate parallel edges. A cyclic matching fills the unused ports. Rounding cuts by majority gives the lower bound with a fixed positive coefficient $1/D$. This is Proposition 6, with the order bound from its proof.
-/

namespace Lax113256.CubicReplacement

open Lax641446.GapReduction Lax113256.Hierarchies Lax113256.WidthInstances

axiom replacement : ∃ C D : ℕ, 0 < C ∧ 0 < D ∧ ∀ (h : ℕ), 0 < h →
    ∀ M : Formula → Multigraph, Polytime encodeFormula Multigraph.bits M →
    Multigraph.BoundedEdges M → (∀ F, h ≤ (M F).n) →
    ∃ R : Formula → Lax113256.WidthInstances.Instance, Polytime encodeFormula Instance.bits R ∧ ∀ F,
      let s := (M F).n ^ 2
      (R F).k = C*s + 1 ∧ h*s ≤ (R F).G.n ∧
      (HasLoad (M F).multiplicity (40002*s) → HasLoad (unitWeight (R F).G) (C*s)) ∧
      (CartesianPower.Expands h (M F) → Expands (R F).G (h*s) D)

end Lax113256.CubicReplacement
