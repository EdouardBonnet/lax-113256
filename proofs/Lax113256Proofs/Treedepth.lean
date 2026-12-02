import Lax113256.WidthBounds
import Mathlib.Tactic

namespace Lax113256Proofs.Treedepth

open Lax113256.Hierarchies Lax113256.WidthInstances Lax183560.TreeDepth
open Lax183560
open List in
private def HasPaths (G : CubicGraph) (t : BranchDecompositions.BinaryTree (Fin G.n)) : Prop :=
  ∃ path : Fin G.n → List (Fin G.n),
    (∀ x ∈ t.leaves, (path x).getLast? = some x) ∧
    (∀ x ∈ t.leaves, (path x).length ≤ load (unitWeight G) t + 1) ∧
    ∀ u ∈ t.leaves, ∀ v ∈ t.leaves, G.graph.Adj u v → path u <+: path v ∨ path v <+: path u

open scoped Classical in
private theorem left_endpoints (G : CubicGraph) (L R : Side G.n) :
    (L.filter (fun u => ∃ v ∈ R, G.graph.Adj u v)).card ≤ between (unitWeight G) L R := by
  classical
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro u _
  split
  · rename_i h
    obtain ⟨v,hv,edge⟩ := h
    have one := Finset.single_le_sum (f := fun v => unitWeight G u v) (fun _ _ => Nat.zero_le _) hv
    simpa [unitWeight,edge] using one
  · exact Nat.zero_le _

open List in
private theorem paths (G : CubicGraph) (t : BranchDecompositions.BinaryTree (Fin G.n)) : HasPaths G t := by
  classical
  induction t with
  | leaf v =>
    refine ⟨fun x => [x],by simp,by simp [load],?_⟩
    simp [BranchDecompositions.BinaryTree.leaves]
  | fork l r il ir =>
    obtain ⟨leftPath, leftLast, leftHeight, leftEdge⟩ := il
    obtain ⟨rightPath, rightLast, rightHeight, rightEdge⟩ := ir
    let L := l.leaves.toFinset
    let R := r.leaves.toFinset
    let X := L.filter (fun u => ∃ v ∈ R, G.graph.Adj u v)
    let chain := X.toList
    let child (x : Fin G.n) := if x ∈ l.leaves then leftPath x else rightPath x
    let path (x : Fin G.n) := if x ∈ X then chain.take (chain.idxOf x + 1) else chain ++ child x
    have total : chain.length ≤ between (unitWeight G) L R := by simpa [chain,X] using left_endpoints G L R
    have small (x) (hx : x ∈ X) : path x <+: chain := by simp only [path,if_pos hx]; exact List.take_prefix _ _
    have big (x) (hx : x ∉ X) : chain <+: path x := by simp [path,hx]
    have childLast (x) (hx : x ∈ (BranchDecompositions.BinaryTree.fork l r).leaves) : (child x).getLast? = some x := by
      by_cases h : x ∈ l.leaves
      · simpa [child,h] using leftLast x h
      · have hr : x ∈ r.leaves := (List.mem_append.mp hx).resolve_left h
        simpa [child,h] using rightLast x hr
    refine ⟨path,?_,?_,?_⟩
    · intro x hx
      by_cases h : x ∈ X
      · have mem : x ∈ chain := by simpa [chain] using h
        have ix := List.idxOf_lt_length_of_mem mem
        have e := List.take_append_getElem (l := chain) (i := chain.idxOf x) ix
        rw [List.getElem_idxOf ix] at e
        simp [path,h,← e]
      · simp [path,h,childLast x hx]
    · intro x hx
      change (path x).length ≤ between (unitWeight G) L R + max (load (unitWeight G) l) (load (unitWeight G) r) + 1
      by_cases h : x ∈ X
      · have le := (small x h).length_le; omega
      · have hchild : (child x).length ≤ max (load (unitWeight G) l) (load (unitWeight G) r) + 1 := by
          by_cases hl : x ∈ l.leaves
          · simp only [child,if_pos hl]; have := leftHeight x hl; omega
          · simp only [child,if_neg hl]; have := rightHeight x ((List.mem_append.mp hx).resolve_left hl); omega
        simp only [path,if_neg h,List.length_append]; omega
    · intro u hu v hv edge
      by_cases us : u ∈ X
      · by_cases vs : v ∈ X
        · exact List.prefix_or_prefix_of_prefix (small u us) (small v vs)
        · exact Or.inl ((small u us).trans (big v vs))
      · by_cases vs : v ∈ X
        · exact Or.inr ((small v vs).trans (big u us))
        · have same : child u <+: child v ∨ child v <+: child u := by
            by_cases ul : u ∈ l.leaves <;> by_cases vl : v ∈ l.leaves
            · simpa [child,ul,vl] using leftEdge u ul v vl edge
            · have vr := (List.mem_append.mp hv).resolve_left vl
              exact False.elim (us (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ul,v,List.mem_toFinset.mpr vr,edge⟩))
            · have ur := (List.mem_append.mp hu).resolve_left ul
              exact False.elim (vs (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr vl,u,List.mem_toFinset.mpr ur,edge.symm⟩))
            · simpa [child,ul,vl] using rightEdge u ((List.mem_append.mp hu).resolve_left ul) v ((List.mem_append.mp hv).resolve_left vl) edge
          simp only [path,if_neg us,if_neg vs]
          rcases same with ⟨rest,e⟩ | ⟨rest,e⟩
          · exact Or.inl ⟨rest, by simp [← e,List.append_assoc]⟩
          · exact Or.inr ⟨rest, by simp [← e,List.append_assoc]⟩

open List in
/--
---
conclusion: Lax113256.WidthBounds.depth_bound
---
At each fork put the left endpoints of its crossing edges in a chain. Below it put the forests from the two children. Prefixes of the resulting vertex paths form a forest whose depth on a branch is bounded by the sibling cuts and its final leaf.
-/
theorem depth_bound (G : CubicGraph) (b : ℕ) (T : HasLoad (unitWeight G) b) : treedepth G.graph ≤ b+1 := by
  obtain ⟨t,⟨_,all⟩,bound⟩ := T
  obtain ⟨path, endsAt, pathHeight, alongEdge⟩ := paths G t
  have mem (x : Fin G.n) : x ∈ t.leaves := List.mem_toFinset.mp (all ▸ Finset.mem_univ x)
  have inj : Function.Injective path := by
    intro x y e
    have last := congrArg List.getLast? e
    simpa [endsAt x (mem x),endsAt y (mem y)] using last
  let A (x y : Fin G.n) := path x <+: path y ∧ (path x).length < (path y).length
  have compare {u v : Fin G.n} (h : path u <+: path v) : u = v ∨ A u v := by
    by_cases e : (path u).length = (path v).length
    · exact Or.inl (inj (h.eq_of_length e))
    · exact Or.inr ⟨h,lt_of_le_of_ne h.length_le e⟩
  let F : Lax183560.AncestorForest.AncestorForest (Fin G.n) := {
    ancestor := A
    transitive := ⟨fun _ _ _ h g => ⟨h.1.trans g.1, h.2.trans g.2⟩⟩
    irreflexive := ⟨fun x h => (Nat.lt_irrefl _) h.2⟩
    ancestors_linearly_ordered := by
      intro u v w ⟨hu,hv⟩
      rcases List.prefix_or_prefix_of_prefix hu.1 hv.1 with h|h
      · exact (compare h).imp_right Or.inl
      · exact (compare h).elim (fun e => Or.inl e.symm) (fun a => Or.inr (Or.inr a)) }
  have pos (x : Fin G.n) : 0 < (path x).length := by
    by_contra! h
    have he : path x = [] := List.length_eq_zero_iff.mp (by omega)
    have last := endsAt x (mem x); simp [he] at last
  apply Nat.sInf_le
  refine ⟨F,?_,fun x => ⟨(path x).length-1,?_⟩,?_⟩
  · intro u v edge
    rcases alongEdge u (mem u) v (mem v) edge with h|h
    · exact Or.inl ((compare h).resolve_left edge.ne)
    · exact Or.inr ((compare h).resolve_left edge.ne.symm)
  · have := pathHeight x (mem x); omega
  · intro u v h
    change (path u).length - 1 < (path v).length - 1
    have := h.2; have := pos u; omega

end Lax113256Proofs.Treedepth
