import Lax183560.BranchDecompositions
import Lax641446.GapReduction

/-!
---
title: Sibling cuts along a branch
type: definition
---
At a split in a binary tree, count edges between the two child leaf sets. The load of a branch is the sum of these counts along the path to its leaf. The maximum load is computed recursively by adding the sibling cut to the larger of the two child loads. Multiplicities count parallel edges.
-/

namespace Lax113256.Hierarchies

open Lax183560.BranchDecompositions Lax641446.GapReduction

variable {n : ℕ}
abbrev Side (n : ℕ) := Finset (Fin n)
abbrev Weight (n : ℕ) := Fin n → Fin n → ℕ

def between (w : Weight n) (A B : Side n) : ℕ := ∑ u ∈ A, ∑ v ∈ B, w u v

def boundary (w : Weight n) (S : Side n) : ℕ := between w S (Finset.univ \ S)

def load (w : Weight n) : Lax183560.BranchDecompositions.BinaryTree (Fin n) → ℕ
  | .leaf _ => 0
  | .fork l r => between w l.leaves.toFinset r.leaves.toFinset + max (load w l) (load w r)

def HasLoad (w : Weight n) (k : ℕ) : Prop :=
  ∃ T : Lax183560.BranchDecompositions.BinaryTree (Fin n), T.Valid Finset.univ ∧ load w T ≤ k

structure Multigraph where
  n : ℕ
  multiplicity : Weight n
  symmetric : ∀ i j, multiplicity i j = multiplicity j i
  loopless : ∀ i, multiplicity i i = 0

def Multigraph.bits (M : Multigraph) : BitString := encodeNat M.n ++
  (List.finRange M.n).flatMap (fun i => (List.finRange M.n).flatMap (fun j => encodeNat (M.multiplicity i j)))

/-- The sum of the multiplicities over unordered vertex pairs. -/
def Multigraph.edgeCount (M : Multigraph) : ℚ :=
  (∑ x, ∑ y, (M.multiplicity x y : ℚ)) / 2

/-- A uniform bound on the number of incidences that must be wired explicitly. -/
def Multigraph.BoundedEdges {α : Type} (M : α → Multigraph) : Prop :=
  ∃ B : ℕ, ∀ x, (M x).edgeCount ≤ (B : ℚ) * ((M x).n : ℚ)^2

end Lax113256.Hierarchies
