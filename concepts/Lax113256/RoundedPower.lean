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

def rawEdge (J : Graph) : (d : ℕ) → Tuple J.n d → Tuple J.n d → ℚ
  | 0 => fun _ _ => 0
  | k+1 => fun (i,x) (j,y) =>
      (if x = y then J.capacity i j else 0) + (if i = j then rawEdge J k x y else 0)

theorem raw_symmetric (J : Graph) (k : ℕ) (x y : Tuple J.n k) :
    rawEdge J k x y = rawEdge J k y x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨i,x⟩ := x
    obtain ⟨j,y⟩ := y
    by_cases h : x = y <;> by_cases g : i = j <;>
      simp [rawEdge,J.symmetric i j,ih x y,h,g,eq_comm]

theorem raw_diagonal (J : Graph) (k : ℕ) (x : Tuple J.n k) : rawEdge J k x x = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => obtain ⟨i,x⟩ := x; simp [rawEdge,J.diagonal,ih]

/-- The base-`n` index of a tuple, with the first coordinate most significant. -/
def tupleIndex (n : ℕ) : (d : ℕ) → Tuple n d ≃ Fin (n^d)
  | 0 => Equiv.ofUnique Unit (Fin 1)
  | d+1 => (Equiv.prodCongr (Equiv.refl _) (tupleIndex n d)).trans
      (finProdFinEquiv.trans (finCongr (by rw [pow_succ,Nat.mul_comm])))

def roundedGraph (J : Graph) (d : ℕ) : Multigraph where
  n := J.n ^ d
  multiplicity u v :=
    ⌈(J.n : ℚ)^(d+1) * rawEdge J d ((tupleIndex J.n d).symm u) ((tupleIndex J.n d).symm v)⌉₊
  symmetric u v := by rw [raw_symmetric]
  loopless u := by simp [raw_diagonal]

def Numbered (J : Graph) (d : ℕ) (M : Multigraph) (e : Tuple J.n d ≃ Fin M.n) : Prop :=
  ∀ x y, M.multiplicity (e x) (e y) = ⌈(J.n : ℚ)^(d+1) * rawEdge J d x y⌉₊

axiom dimension (h : ℕ) (W : ℚ) :
  ∃ d : ℕ, 0 < d ∧ h ≤ 2^d ∧ (d:ℚ)*W*q^(d-1) ≤ 1

/-- The bit-complexity statement for the explicit rounded adjacency matrix. -/
axiom writer (d : ℕ) (hd : 0 < d) : Polytime encodeGraph Multigraph.bits (fun J => roundedGraph J d)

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
