import Lax113256Proofs.AssemblyCuts
import Lax113256Proofs.Carving

namespace Lax113256Proofs.AssemblyTrees

open Lax113256.CubicWiring Lax113256.Hierarchies Lax113256.WidthInstances
open Lax113256Proofs.AssemblyCuts Lax113256Proofs.WeightedHierarchy Lax183560
noncomputable section
open scoped Classical

variable {M : Multigraph} {c A : ℕ} (W : Assembly M c A)

private theorem leaf_width {n : ℕ} (t : BranchDecompositions.BinaryTree (Fin n)) (m : Side n → ℕ) (i : Fin n) (hi : i ∈ t.leaves) :
    m {i} ≤ t.cutWidth m := by
  induction t with
  | leaf v =>
    obtain rfl : i = v := by simpa [BranchDecompositions.BinaryTree.leaves] using hi
    exact le_rfl
  | fork l r il ir =>
    rcases List.mem_append.mp hi with h|h
    · exact (il h).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (ir h).trans ((le_max_right _ _).trans (le_max_right _ _))

private theorem request_le {b : ℕ} (h : HasLoad M.multiplicity b) (size : M.n^2 ≤ b) : request M ≤ b := by
  obtain ⟨t,vt,hb⟩ := h
  refine max_le size (Finset.sup_le fun i _ => ?_)
  have all := vt.2
  have inside : i ∈ t.leaves := List.mem_toFinset.mp (all ▸ Finset.mem_univ i)
  have leaf := leaf_width t (boundary M.multiplicity) i inside
  have br := Carving.tree_boundary M.multiplicity M.symmetric t
  have root : boundary M.multiplicity t.leaves.toFinset = 0 := by simp [all,boundary,between]
  rw [root,zero_add] at br
  suffices incidence M i = boundary M.multiplicity {i} by rw [this]; exact leaf.trans (br.trans hb)
  have eq := Finset.sum_sdiff (f := M.multiplicity i) (Finset.subset_univ ({i} : Side M.n))
  simpa [incidence,boundary,between,M.loopless] using eq.symm

private theorem load_cast {n : ℕ} (w : Weight n) (t : BranchDecompositions.BinaryTree (Fin n)) :
    branchLoad (fun u v => (w u v : ℚ)) t = (load w t : ℚ) := by
  induction t with
  | leaf => rfl
  | fork l r il ir => simp [branchLoad,load,il,ir,rectangle,between,Nat.cast_max]

private theorem unary_degree (G : CubicGraph) (v : Fin G.n) : ∑ u, unitWeight G v u = 3 := by
  have eq : (Finset.univ.filter (G.graph.Adj v)) = (G.graph.neighborSet v).toFinset := by ext; simp
  calc
    _ = (Finset.univ.filter (G.graph.Adj v)).card := by simp only [Finset.card_filter,unitWeight]
    _ = 3 := by rw [eq,← Set.ncard_eq_toFinset_card',G.cubic]

private theorem terminal (i : Fin M.n) (positive : 0 < W.gadget.n) :
    ∃ t : BranchDecompositions.BinaryTree (Fin W.output.n), t.Valid (copies W {i}) ∧ load (unitWeight W.output) t ≤ 2*W.gadget.n := by
  let w := unitWeight W.output
  let X := copies W {i}
  have ne : X.Nonempty := ⟨W.number (i,⟨0,positive⟩),(in_copies W {i} _).mpr (Finset.mem_singleton_self i)⟩
  obtain ⟨t,vt,weight⟩ := terminal_tree (fun u v => (w u v : ℚ)) (fun _ _ => Nat.cast_nonneg _)
    (fun u v => by simp [w,unitWeight,W.output.graph.adj_comm u v]) X ne
  have row (v : Fin W.output.n) : ∑ u ∈ X, w v u ≤ 3 :=
    (Finset.sum_le_sum_of_subset (Finset.subset_univ X)).trans_eq (unary_degree W.output v)
  have total := Finset.sum_le_sum (s := X) (fun v _ => row v)
  have card : X.card = W.gadget.n := by simp [X,copies_card]
  have total' : (∑ v ∈ X, ∑ u ∈ X, w v u) ≤ 3 * W.gadget.n := by simpa [card,Nat.mul_comm] using total
  have rational : (∑ v ∈ X, ∑ u ∈ X, (w v u : ℚ)) ≤ 3*(W.gadget.n : ℚ) := by exact_mod_cast total'
  rw [load_cast] at weight
  change (load w t : ℚ) ≤ (∑ v ∈ X, ∑ u ∈ X, (w v u : ℚ))/2 at weight
  refine ⟨t,vt,?_⟩
  exact_mod_cast (show (load w t : ℚ) ≤ 2*(W.gadget.n : ℚ) by linarith [Nat.cast_nonneg (α:=ℚ) W.gadget.n])

private theorem graft (t : BranchDecompositions.BinaryTree (Fin M.n)) (nd : t.leaves.Nodup) (positive : 0 < W.gadget.n) :
    ∃ r : BranchDecompositions.BinaryTree (Fin W.output.n), r.Valid (copies W t.leaves.toFinset) ∧
      load (unitWeight W.output) r ≤ 2*load M.multiplicity t + 2*W.gadget.n := by
  induction t with
  | leaf i => simpa [BranchDecompositions.BinaryTree.leaves,load] using terminal W i positive
  | fork l r il ir =>
    obtain ⟨hl,hr,dis⟩ := List.nodup_append.mp nd
    obtain ⟨x,vx,lx⟩ := il hl
    obtain ⟨y,vy,ly⟩ := ir hr
    have dj : Disjoint l.leaves.toFinset r.leaves.toFinset := Finset.disjoint_left.mpr
      fun v hv hv' => dis _ (List.mem_toFinset.mp hv) _ (List.mem_toFinset.mp hv') rfl
    refine ⟨x.fork y,?_,?_⟩
    · rw [BranchDecompositions.BinaryTree.leaves,List.toFinset_append,copies_union]
      exact fork_valid vx vy (copies_disjoint W dj)
    · simp only [load,vx.2,vy.2,between_copies W dj]
      omega

/--
---
conclusion: Lax113256.CubicWiring.lifted
---
The leaf edge boundary bounds the degree of every multigraph vertex. Substitute a tree
on each copy for its leaf. Original splits contribute twice their previous load.
All splits inside one copy can be paid for by its internal edges, at most $3\ell/2$.
-/
theorem lifted (size : 0 < M.n) (h : HasLoad M.multiplicity (40002*M.n^2)) :
    HasLoad (unitWeight W.output) (40002*(2+2*c)*M.n^2) := by
  have req := request_le h (by omega)
  have len := W.upper.trans (Nat.mul_le_mul_left c req)
  have positive : 0 < W.gadget.n := (pow_pos size 2).trans_le W.lower
  obtain ⟨t,vt,bound⟩ := h
  obtain ⟨x,vx,bx⟩ := graft W t vt.1 positive
  rw [vt.2,copies_all] at vx
  refine ⟨x,vx,?_⟩
  nlinarith only [bx,bound,len]

end
end Lax113256Proofs.AssemblyTrees
