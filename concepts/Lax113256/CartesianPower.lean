import Lax641446.ReweightedInstances
import Lax113256.Hierarchies

/-!
---
title: A hierarchy of cuts in a Cartesian power
type: lemma
---
Choose a fixed dimension from $h$ and the total weight bound. Scale each coordinate copy by $1/\nu^{d-1}$, then round up edge multiplicities after multiplying by $s=n^2$. A balanced cut supplies one split per coordinate. Changing coordinates one at a time transfers the soundness inequality to the product. This is Lemma 4.
-/

namespace Lax113256.CartesianPower

open Lax641446.FiniteCuts Lax641446.GapReduction Lax641446.Clusters Lax113256.Hierarchies

def Expands (h : ℕ) (M : Multigraph) : Prop := ∀ S : Side M.n,
  h * S.card * (M.n - S.card) ≤ boundary M.multiplicity S

axiom reduction (h : ℕ) (hh : 0 < h) (W : ℚ) (J : Formula → Graph)
    (time : Polytime encodeFormula encodeGraph J) (weight : ∀ F, totalWeight (J F) ≤ W) :
  ∃ M : Formula → Multigraph, Polytime encodeFormula Multigraph.bits M ∧ Multigraph.BoundedEdges M ∧ ∀ F,
    h ≤ (M F).n ∧
    (Lax641446.ReweightedInstances.Yes (J F) → HasLoad (M F).multiplicity (40002 * (M F).n^2)) ∧
    (Lax641446.ReweightedInstances.No h (J F) → Expands h (M F))

end Lax113256.CartesianPower
