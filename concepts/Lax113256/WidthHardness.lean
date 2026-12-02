import Lax113256.WidthInstances

/-!
---
title: Constant-factor hardness of treewidth and related parameters
type: theorem
---
For every fixed real $r>1$, a polynomial-time reduction from 3-CNF satisfiability produces a simple cubic bipartite graph $G$ and an integer $k\ge1$. A satisfiable formula gives $\max\{\operatorname{td}(G),\operatorname{cutw}(G)\}\le k$. An unsatisfiable formula gives $\operatorname{tw}(G)>rk$. This is Theorem 1.
-/

namespace Lax113256.WidthHardness

open Lax641446.GapReduction Lax113256.WidthInstances Lax183560.TreeDepth Lax228581.Treewidth

axiom hardness (r : ℝ) (hr : 1 < r) :
  ∃ R : Formula → Lax113256.WidthInstances.Instance, Polytime encodeFormula Instance.bits R ∧ ∀ F,
    (Satisfiable F → max (treedepth (R F).G.graph) (cutwidth (R F).G) ≤ (R F).k) ∧
    (¬ Satisfiable F → r * (R F).k < (treewidth (R F).G.graph : ℝ))

end Lax113256.WidthHardness
