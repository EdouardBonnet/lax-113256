import Lax113256.PortExpanders
import Lax113256.LayoutBounds

/-!
---
title: The copies and external edges of the cubic replacement
type: construction
---
Each vertex of the multigraph indexes one copy of the same port gadget. Internal edges
preserve its expansion. Between two different copies the cubic graph has twice the input
multiplicity, and each vertex is incident with at most 1 such edge.
-/

namespace Lax113256.CubicWiring

open Lax641446.GapReduction Lax113256.Hierarchies Lax113256.WidthInstances Lax920634.EdgeExpansion

def incidence (M : Multigraph) (v : Fin M.n) := ∑ w, M.multiplicity v w

def request (M : Multigraph) := max (M.n^2) (Finset.univ.sup (incidence M))

structure Assembly (M : Multigraph) (c A : ℕ) where
  output : CubicGraph
  gadget : PortExpanders.Gadget
  number : (Fin M.n × Fin gadget.n) ≃ Fin output.n
  lower : M.n^2 ≤ gadget.n
  upper : gadget.n ≤ c * request M
  expands : ∀ T : Set (Fin gadget.n), min T.ncard Tᶜ.ncard ≤ A*(edgeBoundary gadget.graph T).ncard
  internal : ∀ i a b, gadget.graph.Adj a b → output.graph.Adj (number (i,a)) (number (i,b))
  external_matching : ∀ (p q r : Fin M.n × Fin gadget.n),
    output.graph.Adj (number p) (number q) → output.graph.Adj (number p) (number r) →
    p.1 ≠ q.1 → p.1 ≠ r.1 → q=r
  count : ∀ i j : Fin M.n, i ≠ j →
    ({p : Fin gadget.n × Fin gadget.n | output.graph.Adj (number (i,p.1)) (number (j,p.2))} : Set _).ncard =
      2*M.multiplicity i j

def Assembly.instanceOf {M c A} (W : Assembly M c A) : Lax113256.WidthInstances.Instance :=
  ⟨W.output,40002*(2+2*c)*M.n^2+1,Nat.succ_pos _⟩

/-- The finite graph construction and all its degree and multiplicity identities. -/
axiom exists_assembly (M : Multigraph) (positive : 0 < M.n) {c A : ℕ} (family : PortExpanders.Family c A) :
    Nonempty (Assembly M c A)

axiom wire (c A : ℕ) (hc : 0 < c) (hA : 0 < A) (family : PortExpanders.Family c A)
    (h : ℕ) (hh : 0 < h) (M : Formula → Multigraph) (time : Polytime encodeFormula Multigraph.bits M)
    (bounded : Multigraph.BoundedEdges M) (size : ∀ F, h ≤ (M F).n) :
    ∃ W : (F : Formula) → Assembly (M F) c A, Polytime encodeFormula Instance.bits (fun F => (W F).instanceOf)

axiom rounded {M c A} (W : Assembly M c A) (S : Side W.output.n) : ∃ (U : Side M.n) (j : ℕ),
    S.card ≤ U.card*W.gadget.n+j ∧ U.card*W.gadget.n ≤ S.card+j ∧
    j ≤ A*cut W.output S ∧ 2*boundary M.multiplicity U ≤ cut W.output S+j

axiom lifted {M c A} (W : Assembly M c A) (size : 0 < M.n) :
    HasLoad M.multiplicity (40002*M.n^2) →
    HasLoad (unitWeight W.output) (40002*(2+2*c)*M.n^2)

end Lax113256.CubicWiring
