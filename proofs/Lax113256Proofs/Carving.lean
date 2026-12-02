import Lax113256Proofs.WeightedHierarchy
import Lax113256Proofs.Cutwidth
import Lax113256.LayoutBounds

namespace Lax113256Proofs.Carving

open Lax183560 Lax113256.Hierarchies Lax113256.WidthInstances
open Lax113256.LayoutBounds Lax113256.LayoutParameters
open scoped Classical

/-- Crossing an edge of a child cut means leaving the parent or entering the sibling. -/
private theorem child_boundary {n : ℕ} (w : Weight n) (a b : Side n) :
    boundary w a ≤ boundary w (a ∪ b) + between w a b := by
  let out := Finset.univ \ (a ∪ b)
  have incl : Finset.univ \ a ⊆ out ∪ b := by
    intro x hx
    by_cases hb : x ∈ b
    · exact Finset.mem_union_right _ hb
    · exact Finset.mem_union_left _ (by simpa [out,hb] using hx)
  have row (u : Fin n) : (∑ v ∈ Finset.univ \ a, w u v) ≤
      (∑ v ∈ out, w u v) + ∑ v ∈ b, w u v := by
    exact (Finset.sum_le_sum_of_subset incl).trans
      ((Nat.le_add_right _ _).trans (Finset.sum_union_inter (s₁ := out) (s₂ := b) (f := w u)).le)
  calc
    _ ≤ ∑ u ∈ a, ((∑ v ∈ out, w u v) + ∑ v ∈ b, w u v) := Finset.sum_le_sum fun u _ => row u
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact Nat.add_le_add_right (Finset.sum_le_sum_of_subset Finset.subset_union_left) _

theorem tree_boundary {n : ℕ} (w : Weight n) (sym : ∀ u v, w u v = w v u)
    (T : BranchDecompositions.BinaryTree (Fin n)) :
    T.cutWidth (boundary w) ≤ boundary w T.leaves.toFinset + load w T := by
  induction T with
  | leaf v => simp [BranchDecompositions.BinaryTree.cutWidth,BranchDecompositions.BinaryTree.leaves,load]
  | fork l r il ir =>
    let a := l.leaves.toFinset
    let b := r.leaves.toFinset
    have rev : between w b a = between w a b := by
      unfold between
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => sym y x
    have cl := child_boundary w a b
    have cr := child_boundary w b a
    rw [Finset.union_comm b a,rev] at cr
    change l.cutWidth _ ≤ boundary w a + load w l at il
    change r.cutWidth _ ≤ boundary w b + load w r at ir
    simp only [BranchDecompositions.BinaryTree.cutWidth,BranchDecompositions.BinaryTree.leaves,List.toFinset_append,load]
    change max (boundary w (a ∪ b)) (max (l.cutWidth _) (r.cutWidth _)) ≤
      boundary w (a ∪ b) + (between w a b + max (load w l) (load w r))
    omega

/-- Every binary tree on at least two distinct leaves has a balanced descendant. -/
theorem balanced_node {n : ℕ} (hn : 2 ≤ n) (f : Side n → ℕ) (T : BranchDecompositions.BinaryTree (Fin n))
    (nd : T.leaves.Nodup) (large : n ≤ 3*T.leaves.length) :
    ∃ S : Side n, n ≤ 3*S.card ∧ 3*S.card ≤ 2*n ∧ f S ≤ T.cutWidth f := by
  induction T with
  | leaf v =>
    refine ⟨{v},?_,?_,le_rfl⟩
    · simpa [BranchDecompositions.BinaryTree.leaves] using large
    · simp; omega
  | fork l r il ir =>
    have sizes : (l.fork r).leaves.length = l.leaves.length+r.leaves.length := by simp [BranchDecompositions.BinaryTree.leaves]
    by_cases small : 3*(l.fork r).leaves.length ≤ 2*n
    · refine ⟨(l.fork r).leaves.toFinset,?_,?_,le_max_left _ _⟩
      · rwa [List.toFinset_card_of_nodup nd]
      · rwa [List.toFinset_card_of_nodup nd]
    · rw [sizes] at small large
      obtain ⟨ln,rn,_⟩ := List.nodup_append.mp nd
      by_cases left : n ≤ 3*l.leaves.length
      · obtain ⟨S,s,b,h⟩ := il ln left
        exact ⟨S,s,b,h.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
      · obtain ⟨S,s,b,h⟩ := ir rn (by omega)
        exact ⟨S,s,b,h.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem balanced_boundary {G : CubicGraph} {H D : ℕ} (hn : 2 ≤ G.n) (expands : Expands G H D)
    {S : Side G.n} (lo : G.n ≤ 3*S.card) (hi : 3*S.card ≤ 2*G.n) : H ≤ 9*D*cut G S := by
  have c : S.card ≤ G.n := by simpa using S.card_le_univ
  have other : G.n ≤ 3*(G.n-S.card) := by omega
  have p := Nat.mul_le_mul_left H (Nat.mul_le_mul lo other)
  have q := expands S
  apply Nat.le_of_mul_le_mul_right _ (show 0 < G.n^2 by positivity)
  nlinarith only [p,q]

theorem tree_lower (G : CubicGraph) (f : Side G.n → ℕ) {c H D : ℕ}
    (compare : ∀ S, cut G S ≤ c*f S) (hn : 2 ≤ G.n) (expand : Expands G H D) :
    H ≤ 9*D*c*treeWidthOfCut f := by
  have one : (Finset.univ : Side G.n).Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  obtain ⟨t,vt,_⟩ := Lax113256Proofs.WeightedHierarchy.terminal_tree (fun _ _ : Fin G.n => (0 : ℚ))
    (fun _ _ => le_rfl) (fun _ _ => rfl) _ one
  have has : {k : ℕ | G.n = 0 ∨ ∃ T : BranchDecompositions.BinaryTree (Fin G.n), T.Valid Finset.univ ∧ T.cutWidth f ≤ k}.Nonempty :=
    ⟨_,Or.inr ⟨t,vt,le_rfl⟩⟩
  obtain (empty | ⟨T,v,h⟩) := Nat.sInf_mem has
  · omega
  have len : T.leaves.length = G.n := by
    rw [← List.toFinset_card_of_nodup v.1,v.2,Finset.card_univ,Fintype.card_fin]
  obtain ⟨S,lo,hi,cutle⟩ := balanced_node hn f T v.1 (by omega)
  exact (balanced_boundary hn expand lo hi).trans (by
    change _ ≤ 9*D*c*treeWidthOfCut f
    rw [Nat.mul_assoc (9*D)]
    exact Nat.mul_le_mul_left _ ((compare S).trans (Nat.mul_le_mul_left _ (cutle.trans h))))

theorem tree_upper (G : CubicGraph) (b : ℕ) (low : HasLoad (unitWeight G) b) :
    treeWidthOfCut (cut G) ≤ b := by
  obtain ⟨T,hv,hl⟩ := low
  have sym (u v : Fin G.n) : unitWeight G u v = unitWeight G v u := by
    simp [unitWeight,G.graph.adj_comm]
  have n := tree_boundary (unitWeight G) sym T
  rw [hv.2] at n
  simp [boundary,between] at n
  apply Nat.sInf_le
  refine Or.inr ⟨T,hv,?_⟩
  rw [funext (Lax113256Proofs.Cutwidth.boundary_eq G)]
  exact n.trans hl

/--
---
conclusion: Lax113256.LayoutBounds.carving
---
Every subtree boundary is bounded by its ancestor sibling cuts. Conversely a binary
decomposition contains a side with between $1/3$ and $2/3$ of the leaves,
so the assumed expansion gives a lower bound on carving-width.
-/
theorem carving : Estimates .carvingWidth := by
  constructor
  · intro G b low
    have p := tree_upper G b low
    simp only [Parameter.value,scale,Nat.cast_one,one_mul]
    exact_mod_cast p.trans (Nat.le_add_right b 2)
  · intro G H D hn _ _ _ neg
    have p := tree_lower G (cut G) (c := 1) (fun S => by simp) hn neg
    change H ≤ 9*D*1*treeWidthOfCut (cut G) at p
    simp only [Parameter.value,scale,Nat.cast_one,mul_one]
    exact_mod_cast (show H ≤ 1000 * D * (treeWidthOfCut (cut G)+1) by
      nlinarith only [p,Nat.zero_le D,Nat.zero_le (D*treeWidthOfCut (cut G))])

end Lax113256Proofs.Carving
