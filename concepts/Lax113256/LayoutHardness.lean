import Lax113256.LayoutParameters

/-!
---
title: Constant-factor hardness of the layout and width objectives
type: corollary
---
For every fixed $r>1$ and each of the 14 objectives in Corollary 2, a polynomial-time reduction on cubic bipartite graphs gives optimum at most $k$ on satisfiable inputs and greater than $rk$ on unsatisfiable inputs. A positive integer threshold is part of the output.
-/

namespace Lax113256.LayoutHardness

open Lax641446.GapReduction Lax113256.WidthInstances Lax113256.LayoutParameters

axiom hardness (P : Parameter) (r : ℝ) (hr : 1 < r) :
  ∃ R : Formula → Lax113256.WidthInstances.Instance, Polytime encodeFormula Instance.bits R ∧ ∀ F,
    (Satisfiable F → P.value (R F).G ≤ (R F).k) ∧
    (¬ Satisfiable F → r * (R F).k < P.value (R F).G)

end Lax113256.LayoutHardness
