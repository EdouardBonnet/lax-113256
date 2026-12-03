import Lax113256.CubicWiring
import Lax113256Proofs.FiberRounding
import Lax113256Proofs.Cutwidth
import Lax920634Proofs.Relabel

namespace Lax113256Proofs.AssemblyCuts

open Lax113256.CubicWiring Lax113256.Hierarchies Lax113256.WidthInstances Lax920634.EdgeExpansion
open Lax113256Proofs.FiberRounding
noncomputable section
open scoped Classical

variable {M : Multigraph} {c A : ℕ} (W : Assembly M c A)

def copies (U : Side M.n) : Side W.output.n := (whole (l := W.gadget.n) U).map W.number.toEmbedding

@[simp] theorem in_copies (U : Side M.n) (p : Fin M.n × Fin W.gadget.n) :
    W.number p ∈ copies W U ↔ p.1 ∈ U := by simp [copies,whole]

theorem copies_disjoint {U V : Side M.n} (dj : Disjoint U V) : Disjoint (copies W U) (copies W V) := by
  apply Finset.disjoint_left.mpr
  intro z hz hv; obtain ⟨p,rfl⟩ := W.number.surjective z
  exact Finset.disjoint_left.mp dj ((in_copies W U _).mp hz) ((in_copies W V _).mp hv)

theorem copies_union (U V : Side M.n) : copies W (U∪V) = copies W U ∪ copies W V := by
  ext z; obtain ⟨p,rfl⟩ := W.number.surjective z; simp

theorem copies_all : copies W Finset.univ = Finset.univ := by
  ext z; obtain ⟨p,rfl⟩ := W.number.surjective z; simp

theorem copies_compl (U : Side M.n) : Finset.univ \ copies W U = copies W (Finset.univ \ U) := by
  ext z; obtain ⟨p,rfl⟩ := W.number.surjective z; simp

theorem copies_card (U : Side M.n) : (copies W U).card = U.card*W.gadget.n := by simp [copies,whole]

private theorem pair_count (u v : Fin M.n) (ne : u ≠ v) :
    ∑ a, ∑ b, unitWeight W.output (W.number (u,a)) (W.number (v,b)) = 2*M.multiplicity u v := by
  rw [← W.count u v ne]
  let E := Finset.univ.filter fun p : Fin W.gadget.n × Fin W.gadget.n => W.output.graph.Adj (W.number (u,p.1)) (W.number (v,p.2))
  have eq : {p : Fin W.gadget.n × Fin W.gadget.n | W.output.graph.Adj (W.number (u,p.1)) (W.number (v,p.2))} = (E : Set _) := by ext; simp [E]
  rw [eq,Set.ncard_coe_finset,Finset.card_filter,Fintype.sum_prod_type]
  rfl

theorem between_copies {U V : Side M.n} (dj : Disjoint U V) :
    between (unitWeight W.output) (copies W U) (copies W V) = 2*between M.multiplicity U V := by
  simp only [copies,whole,between,Finset.sum_map,Finset.sum_product,Equiv.toEmbedding_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j hj => pair_count W _ _ (Finset.disjoint_left.mp dj hi ∘ (fun h => h ▸ hj))

private theorem cut_copies (U : Side M.n) : cut W.output (copies W U) = 2*boundary M.multiplicity U := by
  rw [Cutwidth.boundary_eq,boundary,copies_compl]
  exact between_copies W (Finset.disjoint_left.mpr (fun x hx hc => (Finset.mem_sdiff.mp hc).2 hx))

private theorem cut_on_copies (T : Finset (Fin M.n × Fin W.gadget.n)) :
    (edgeBoundary (W.output.graph.comap W.number) (T : Set _)).ncard = cut W.output (T.map W.number.toEmbedding) := by
  rw [Lax920634Proofs.Relabel.boundary_card_comap,cut,Finset.coe_map]; rfl

/--
---
conclusion: Lax113256.CubicWiring.rounded
---
Round each copy toward its majority. Its internal expander edges pay for all changes.
Each changed endpoint is incident with at most 1 external edge. Counting the external
edges between whole copies gives twice the boundary of the projected multigraph cut.
-/
theorem rounded (S : Side W.output.n) : ∃ (U : Side M.n) (j : ℕ),
    S.card ≤ U.card*W.gadget.n+j ∧ U.card*W.gadget.n ≤ S.card+j ∧
    j ≤ A*cut W.output S ∧ 2*boundary M.multiplicity U ≤ cut W.output S+j := by
  let G := W.output.graph.comap W.number
  let T := S.map W.number.symm.toEmbedding
  have back : T.map W.number.toEmbedding = S := by
    ext x; simp [T]
  let U := majority T
  let R := whole (l := W.gadget.n) U
  let j := (flips T R).card
  have hw : R.card = U.card*W.gadget.n := by simp [R,whole]
  have ht : T.card = S.card := Finset.card_map _
  obtain ⟨lo,hi⟩ := size_bounds T R
  have actual : (edgeBoundary G (T : Set _)).ncard = cut W.output S := (cut_on_copies W T).trans (congrArg (cut W.output) back)
  have moved := moved_bound W.gadget.graph G A W.internal W.expands T
  have cover := external_bound G W.external_matching T R
  have all_ext : external G R = (edgeBoundary G (R : Set _)).toFinset := by
    apply Finset.filter_true_of_mem
    intro p hp; obtain ⟨hu,hv,_⟩ := Set.mem_toFinset.mp hp
    intro eqv
    apply hv
    have ui : p.1.1 ∈ U := (Finset.mem_product.mp hu).1
    exact Finset.mem_product.mpr ⟨eqv ▸ ui,Finset.mem_univ _⟩
  rw [all_ext,← Set.ncard_eq_toFinset_card',cut_on_copies] at cover
  change cut W.output (copies W U) ≤ _ at cover
  rw [cut_copies,actual] at cover
  exact ⟨U,j,by rwa [ht,hw] at lo,by rwa [ht,hw] at hi,actual ▸ moved,cover⟩

end
end Lax113256Proofs.AssemblyCuts
