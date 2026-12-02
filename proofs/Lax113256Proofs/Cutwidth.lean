import Lax113256.WidthBounds
import Mathlib.Tactic

namespace Lax113256Proofs.Cutwidth

open Lax113256.Hierarchies Lax113256.WidthInstances
open Lax183560

private theorem union_sum {n : ℕ} (A B : Side n) (f : Fin n → ℕ) :
    ∑ u ∈ A ∪ B, f u ≤ (∑ u ∈ A, f u) + ∑ u ∈ B, f u :=
  (Nat.le_add_right _ _).trans (Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)).le

private theorem prefix_bound {n : ℕ} (w : Weight n)
    (T : BranchDecompositions.BinaryTree (Fin n)) (i : ℕ) :
    between w (T.leaves.take i).toFinset (T.leaves.drop i).toFinset ≤ load w T := by
  induction T generalizing i with
  | leaf v => cases i <;> simp [BranchDecompositions.BinaryTree.leaves,between,load]
  | fork l r il ir =>
    simp only [BranchDecompositions.BinaryTree.leaves,load]
    by_cases h : i ≤ l.leaves.length
    · rw [List.take_append_of_le_length h,List.drop_append_of_le_length h,List.toFinset_append]
      let A := (l.leaves.take i).toFinset
      let B := (l.leaves.drop i).toFinset
      have sub : A ⊆ l.leaves.toFinset := fun v hv => List.mem_toFinset.mpr (List.take_subset i _ (List.mem_toFinset.mp hv))
      calc
        _ ≤ between w A B + between w A r.leaves.toFinset := by
          unfold between
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun u _ => union_sum _ _ _
        _ ≤ load w l + between w l.leaves.toFinset r.leaves.toFinset :=
          Nat.add_le_add (il i) (Finset.sum_le_sum_of_subset sub)
        _ ≤ _ := by omega
    · let j := i-l.leaves.length
      have e : i = l.leaves.length + j := by dsimp [j]; omega
      rw [e,List.take_length_add_append,List.drop_length_add_append,List.toFinset_append]
      let A := (r.leaves.take j).toFinset
      let B := (r.leaves.drop j).toFinset
      have sub : B ⊆ r.leaves.toFinset := fun v hv => List.mem_toFinset.mpr (List.drop_subset j _ (List.mem_toFinset.mp hv))
      calc
        _ ≤ between w l.leaves.toFinset B + between w A B := union_sum _ _ _
        _ ≤ between w l.leaves.toFinset r.leaves.toFinset + load w r :=
          Nat.add_le_add (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset sub) (ir j)
        _ ≤ _ := by omega

private theorem boundary_eq (G : CubicGraph) (S : Side G.n) : cut G S = boundary (unitWeight G) S := by
  classical
  let E := (S ×ˢ (Finset.univ \ S)).filter (fun e => G.graph.Adj e.1 e.2)
  have hE : Lax920634.EdgeExpansion.edgeBoundary G.graph (S : Set _) = (E : Set _) := by
    ext e; simp [Lax920634.EdgeExpansion.edgeBoundary,E,and_assoc]
  rw [cut,hE,Set.ncard_coe_finset]
  dsimp [E]
  rw [Finset.card_filter, Finset.sum_product]
  rfl

/--
---
conclusion: Lax113256.WidthBounds.order_bound
---
Read the leaves from left to right. A prefix splits at most one of the two child orders. Its remaining crossing edges belong to the sibling cut at that node.
-/
theorem order_bound (G : CubicGraph) (b : ℕ) (T : HasLoad (unitWeight G) b) : cutwidth G ≤ b := by
  obtain ⟨t,⟨nodup,all⟩,bound⟩ := T
  have order : Order t.leaves := (List.perm_ext_iff_of_nodup nodup (List.nodup_finRange _)).mpr (by
    intro v; have hv : v ∈ t.leaves.toFinset := all ▸ Finset.mem_univ v
    simp [List.mem_toFinset.mp hv])
  apply Nat.sInf_le
  refine ⟨t.leaves,order,?_⟩
  intro i
  have part := List.take_append_drop i t.leaves
  have disj := (List.nodup_append.mp (part.symm ▸ nodup : (t.leaves.take i ++ t.leaves.drop i).Nodup)).2.2
  have complement : Finset.univ \ (t.leaves.take i).toFinset = (t.leaves.drop i).toFinset := by
    ext v
    have member : v ∈ t.leaves := List.mem_toFinset.mp (all ▸ Finset.mem_univ _)
    rw [← part,List.mem_append] at member
    simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,List.mem_toFinset]
    exact ⟨fun h => member.resolve_left h, fun h h' => disj v h' v h rfl⟩
  rw [boundary_eq,boundary,complement]
  exact (prefix_bound _ t i).trans bound

end Lax113256Proofs.Cutwidth
