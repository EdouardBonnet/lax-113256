import Lax113256.CartesianPower
import Lax113256.PowerCuts

/-!
---
title: Rounding the weighted Cartesian power
type: construction
---
Number the tuples and round the scaled capacity of each pair upwards. An edge changing one coordinate has its original capacity multiplied by $\nu^{d+1}$, where $\nu$ is the base order. In the positive case, the first $d$ splits have geometrically decreasing weights, the remaining box has total weight at most $dWq^{d-1}$, and rounding adds at most one unit per pair.
-/

namespace Lax113256.RoundedPower

open Lax641446.FiniteCuts Lax641446.GapReduction Lax641446.Clusters Lax113256.Hierarchies Lax113256.PowerCuts

def q : ℚ := 39999 / 40000

noncomputable def rawEdge (J : Graph) : (d : ℕ) → Tuple J.n d → Tuple J.n d → ℚ := by
  classical
  exact fun d => match d with
    | 0 => fun _ _ => 0
    | k+1 => fun (i,x) (j,y) =>
        (if x = y then J.capacity i j else 0) + (if i = j then rawEdge J k x y else 0)

def Numbered (J : Graph) (d : ℕ) (M : Multigraph) (e : Tuple J.n d ≃ Fin M.n) : Prop :=
  ∀ x y, M.multiplicity (e x) (e y) = ⌈(J.n : ℚ)^(d+1) * rawEdge J d x y⌉₊

axiom dimension (h : ℕ) (W : ℚ) :
  ∃ d : ℕ, 0 < d ∧ h ≤ 2^d ∧ (d:ℚ)*W*q^(d-1) ≤ 1

axiom construct (d : ℕ) (hd : 0 < d) (J : Formula → Graph)
    (time : Polytime encodeFormula encodeGraph J) :
  ∃ M : Formula → Multigraph, Polytime encodeFormula Multigraph.bits M ∧ ∀ F,
    ∃ e : Tuple (J F).n d ≃ Fin (M F).n, Numbered (J F) d (M F) e

axiom edge_count (J : Graph) (d : ℕ) (M : Multigraph) (e : Tuple J.n d ≃ Fin M.n)
    (edges : Numbered J d M e) :
    M.edgeCount ≤ (M.n : ℚ)^2 * (d * totalWeight J + 1)

axiom coordinate_splits (J : Graph) (W : ℚ) (d : ℕ) (hd : 0 < d) (weight : totalWeight J ≤ W)
    (M : Multigraph) (e : Tuple J.n d ≃ Fin M.n) (edges : Numbered J d M e)
    (yes : Lax641446.ReweightedInstances.Yes J) :
    ∃ t : Lax183560.BranchDecompositions.BinaryTree (Fin M.n), t.Valid Finset.univ ∧
      (load M.multiplicity t : ℚ) ≤ (M.n : ℚ)^2 *
        ((∑ j ∈ Finset.range d, q^j) + d*W*q^(d-1)) + (M.n : ℚ)^2

end Lax113256.RoundedPower
