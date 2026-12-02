import Lax113256.RoundedPower
import Lax113256Proofs.Polytime

namespace Lax113256Proofs.RoundedPower

open Lax641446.FiniteCuts Lax641446.GapReduction Lax113256.Hierarchies Lax113256.PowerCuts
open Lax113256.RoundedPower Lax113256Proofs.Polytime

/--
---
conclusion: Lax113256.RoundedPower.construct
---
Number tuples in base $n$, compute their Cartesian capacities coordinate by coordinate, and round the scaled result upwards. Compose the graph writer with the writer of the base graph.
-/
theorem construct (d : ℕ) (hd : 0 < d) (J : Formula → Graph)
    (time : Polytime encodeFormula encodeGraph J) :
    ∃ M : Formula → Multigraph, Polytime encodeFormula Multigraph.bits M ∧ ∀ F,
      ∃ e : Tuple (J F).n d ≃ Fin (M F).n, Numbered (J F) d (M F) e := by
  refine ⟨fun F => roundedGraph (J F) d, compose time (writer d hd),?_⟩
  intro F
  refine ⟨tupleIndex (J F).n d,?_⟩
  intro x y
  change ⌈((J F).n : ℚ)^(d+1) * rawEdge (J F) d
    ((tupleIndex (J F).n d).symm ((tupleIndex (J F).n d) x))
    ((tupleIndex (J F).n d).symm ((tupleIndex (J F).n d) y))⌉₊ = _
  rw [(tupleIndex (J F).n d).symm_apply_apply x,(tupleIndex (J F).n d).symm_apply_apply y]

end Lax113256Proofs.RoundedPower
