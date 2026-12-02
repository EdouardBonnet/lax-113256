import Lax113256.CubicReplacement
import Lax113256.PortExpanders

/-!
---
title: Wiring and rounding the equal-sized vertex gadgets
type: construction
---
Each multigraph vertex is expanded into a copy of the same gadget. Ports used for a multiedge connect opposite color classes in different copies, and unused pairs are linked cyclically. Rounding a cut to whole copies moves at most $A$ times its boundary size many vertices. Each moved vertex can change at most one intercopy crossing.
-/

namespace Lax113256.CubicAssembly

open Lax641446.GapReduction Lax113256.Hierarchies Lax113256.WidthInstances

axiom construct (c A : ℕ) (hc : 0 < c) (hA : 0 < A) (family : PortExpanders.Family c A)
    (h : ℕ) (hh : 0 < h) (M : Formula → Multigraph) (time : Polytime encodeFormula Multigraph.bits M)
    (bounded : Multigraph.BoundedEdges M) (size : ∀ F, h ≤ (M F).n) :
    ∃ R : Formula → Lax113256.WidthInstances.Instance, Polytime encodeFormula Instance.bits R ∧ ∀ F,
      let s := (M F).n ^ 2
      let C := 40002*(2+2*c)
      (R F).k = C*s+1 ∧
      (HasLoad (M F).multiplicity (40002*s) → HasLoad (unitWeight (R F).G) (C*s)) ∧
      ∃ ℓ : ℕ, s ≤ ℓ ∧ (R F).G.n = (M F).n*ℓ ∧
        ∀ S : Side (R F).G.n, ∃ (U : Side (M F).n) (j : ℕ),
          S.card ≤ U.card*ℓ+j ∧ U.card*ℓ ≤ S.card+j ∧
          j ≤ A * cut (R F).G S ∧ 2*boundary (M F).multiplicity U ≤ cut (R F).G S+j

end Lax113256.CubicAssembly
