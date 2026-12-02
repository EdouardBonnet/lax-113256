import Lax113256Proofs.Carving
import Lax113256Proofs.CutMatchings
import Lax113256Proofs.LayoutBounds
import Mathlib.Tactic

namespace Lax113256Proofs.EdgeBranches

open Lax113256.Hierarchies Lax113256.WidthInstances Lax113256.LayoutParameters Lax113256.LayoutBounds
open Lax183560 Lax183560.Branchwidth Lax113256Proofs.CutMatchings Lax113256Proofs.Carving
open scoped Classical

noncomputable section

variable (G : CubicGraph)

private abbrev Edges := Finset (Sym2 (Fin G.n))

private def middle (A : Edges G) : Side G.n := Finset.univ.filter fun v =>
  (∃ e, e ∈ G.graph.edgeSet ∧ e ∈ A ∧ v ∈ e) ∧ (∃ e, e ∈ G.graph.edgeSet ∧ e ∉ A ∧ v ∈ e)

private theorem middle_card (A : Edges G) : (middle G A).card = middleSize G.graph A := by
  unfold middle middleSize
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext v
  simp

private def owned (S : Side G.n) : Edges G := G.graph.edgeFinset.filter fun e => e.out.1 ∈ S

private theorem owned_union (S T : Side G.n) : owned G (S ∪ T) = owned G S ∪ owned G T := by
  ext e; simp [owned,and_or_left]

private theorem owned_disjoint {S T : Side G.n} (h : Disjoint S T) : Disjoint (owned G S) (owned G T) :=
  Finset.disjoint_left.mpr fun _ x y => Finset.disjoint_left.mp h (Finset.mem_filter.mp x).2 (Finset.mem_filter.mp y).2

private theorem edge_repr {V : Type} (e : Sym2 V) : s(e.out.1,e.out.2) = e := e.out_eq

private theorem endpoints {V : Type} {e : Sym2 V} {v : V} (h : v ∈ e) :
    v = e.out.1 ∨ v = e.out.2 := Sym2.mem_iff.mp ((edge_repr e).symm ▸ h)

private theorem edge_adj {e : Sym2 (Fin G.n)} (he : e ∈ G.graph.edgeSet) :
    G.graph.Adj e.out.1 e.out.2 := G.graph.mem_edgeSet.mp ((edge_repr e).symm ▸ he)

private theorem middle_owned (S : Side G.n) : middleSize G.graph (owned G S) ≤ cut G S := by
  let endpoint (p : Edge G) := (s(p.1,p.2)).out.2
  have cross (e : Sym2 (Fin G.n)) (he : e ∈ G.graph.edgeSet) (opposite : e.out.1 ∈ S ↔ e.out.2 ∉ S) :
      e.out.2 ∈ (crossings G S).image endpoint := by
    by_cases first : e.out.1 ∈ S
    · refine Finset.mem_image.mpr ⟨(e.out.1,e.out.2),(mem_cross G S).mpr ⟨first,opposite.mp first,edge_adj G he⟩,?_⟩
      simp [endpoint,edge_repr]
    · have second : e.out.2 ∈ S := by tauto
      refine Finset.mem_image.mpr ⟨(e.out.2,e.out.1),(mem_cross G S).mpr ⟨second,first,(edge_adj G he).symm⟩,?_⟩
      change (s(e.out.2,e.out.1)).out.2 = e.out.2
      rw [Sym2.eq_swap,edge_repr]
  have cover : middle G (owned G S) ⊆ (crossings G S).image endpoint := by
    intro v hv
    obtain ⟨⟨e,ein,fe,ve⟩,⟨j,jin,fj,vj⟩⟩ := (Finset.mem_filter.mp hv).2
    by_cases vs : v ∈ S
    · have jo : j.out.1 ∉ S := fun h => fj (Finset.mem_filter.mpr ⟨G.graph.mem_edgeFinset.mpr jin,h⟩)
      have eq : v = j.out.2 := (endpoints vj).resolve_left (fun h => jo (h ▸ vs))
      rw [eq]
      apply cross j jin
      simp [jo,←eq,vs]
    · have eo := (Finset.mem_filter.mp fe).2
      have eq : v = e.out.2 := (endpoints ve).resolve_left (fun h => vs (h.symm ▸ eo))
      rw [eq]
      apply cross e ein
      simp [eo,←eq,vs]
  rw [← middle_card,← crossings_card]
  exact (Finset.card_le_card cover).trans Finset.card_image_le

private theorem middle_star {v : Fin G.n} {A : Edges G} (hA : A ⊆ owned G {v}) :
    middleSize G.graph A ≤ 4 := by
  let N := G.graph.neighborSet v
  have count : N.toFinset.card = 3 := (Set.ncard_eq_toFinset_card' N) ▸ G.cubic v
  have cover : middle G A ⊆ insert v N.toFinset := by
    intro x hx
    obtain ⟨⟨e,edge,inA,xe⟩,_⟩ := (Finset.mem_filter.mp hx).2
    have vo : e.out.1 = v := Finset.mem_singleton.mp (Finset.mem_filter.mp (hA inA)).2
    rcases endpoints xe with eq|eq
    · exact Finset.mem_insert.mpr (Or.inl (eq.trans vo))
    · apply Finset.mem_insert_of_mem
      change x ∈ (G.graph.neighborSet v).toFinset
      rw [Set.mem_toFinset,←vo,eq]
      exact edge_adj G edge
  rw [← middle_card]
  exact (Finset.card_le_card cover).trans ((Finset.card_insert_le _ _).trans (by rw [count]))

private theorem subtree_bound {V : Type} [DecidableEq V] (f : Finset V → ℕ) (T : BranchDecompositions.BinaryTree V)
    (A : Finset V) (k : ℕ) (localBound : ∀ B ⊆ A, f B ≤ k) (inside : T.leaves.toFinset ⊆ A) : T.cutWidth f ≤ k := by
  induction T with
  | leaf x => exact localBound _ inside
  | fork l r il ir =>
    simp only [BranchDecompositions.BinaryTree.leaves,List.toFinset_append] at inside
    simp only [BranchDecompositions.BinaryTree.cutWidth,max_le_iff,List.toFinset_append]
    exact ⟨localBound _ inside,il (Finset.subset_union_left.trans inside),ir (Finset.subset_union_right.trans inside)⟩

private theorem lift_tree (T : BranchDecompositions.BinaryTree (Fin G.n)) (nd : T.leaves.Nodup) (b : ℕ)
    (small : T.cutWidth (cut G) ≤ b) :
    owned G T.leaves.toFinset = ∅ ∨ ∃ E : BranchDecompositions.BinaryTree (Sym2 (Fin G.n)),
      E.Valid (owned G T.leaves.toFinset) ∧ E.cutWidth (middleSize G.graph) ≤ max 4 b := by
  induction T with
  | leaf v =>
    change owned G [v].toFinset = ∅ ∨ _
    simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq] at *
    by_cases empty : owned G {v} = ∅
    · exact Or.inl empty
    obtain ⟨E,good,_⟩ := Lax113256Proofs.WeightedHierarchy.terminal_tree (fun _ _ : Sym2 (Fin G.n) => (0 : ℚ))
      (fun _ _ => le_rfl) (fun _ _ => rfl) _ (Finset.nonempty_iff_ne_empty.mpr empty)
    refine Or.inr ⟨E,good,?_⟩
    apply (subtree_bound _ E (owned G {v}) 4 (fun _ h => middle_star G h) good.2.subset).trans
    exact le_max_left _ _
  | fork l r il ir =>
    obtain ⟨ln,rn,dis⟩ := List.nodup_append.mp nd
    simp only [BranchDecompositions.BinaryTree.cutWidth,max_le_iff] at small
    simp only [BranchDecompositions.BinaryTree.leaves,List.toFinset_append,owned_union]
    rcases il ln small.2.1 with a|⟨L,vl,bl⟩
    · simpa only [a,Finset.empty_union] using ir rn small.2.2
    rcases ir rn small.2.2 with b0|⟨R,vr,br⟩
    · rw [b0,Finset.union_empty]; exact Or.inr ⟨L,vl,bl⟩
    have dj : Disjoint l.leaves.toFinset r.leaves.toFinset :=
      Finset.disjoint_left.mpr fun x hx hy => dis x (List.mem_toFinset.mp hx) x (List.mem_toFinset.mp hy) rfl
    refine Or.inr ⟨L.fork R,Lax113256Proofs.WeightedHierarchy.fork_valid vl vr (owned_disjoint G dj),?_⟩
    simp only [BranchDecompositions.BinaryTree.cutWidth,List.toFinset_append,vl.2,vr.2,← owned_union,max_le_iff]
    have root := (middle_owned G (l.leaves.toFinset ∪ r.leaves.toFinset)).trans (by simpa using small.1 : _ ≤ b)
    exact ⟨root.trans (le_max_right _ _),bl,br⟩

private theorem cut_single (v : Fin G.n) : cut G {v} = 3 := by
  have eq : crossings G {v} = (G.graph.neighborSet v).toFinset.image (fun u => (v,u)) := by
    ext e; obtain ⟨x,y⟩ := e
    by_cases h : x = v
    · subst x
      simp only [mem_cross,Finset.mem_singleton,Finset.mem_image,Set.mem_toFinset,SimpleGraph.mem_neighborSet]
      constructor
      · rintro ⟨_,_,a⟩; exact ⟨y,a,rfl⟩
      · rintro ⟨z,a,ze⟩; cases ze
        exact ⟨trivial,a.ne.symm,a⟩
    · simp [mem_cross,h,Ne.symm h]
  rw [← crossings_card,eq,Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  exact (Set.ncard_eq_toFinset_card' (G.graph.neighborSet v)) ▸ G.cubic v

private theorem branch_upper (b : ℕ) (low : HasLoad (unitWeight G) b) : branchwidth G.graph ≤ b+2 := by
  apply Nat.sInf_le
  by_cases empty : G.graph.edgeSet = ∅
  · exact Or.inl empty
  obtain ⟨l,order,pref⟩ := Lax113256Proofs.LayoutBounds.small_prefixes G b low
  have three : 3 ≤ b := by
    cases l with
    | nil =>
      have n : G.n = 0 := by simpa using order.length_eq.symm
      apply (empty _).elim
      ext e
      have impossible := e.out.1.isLt
      omega
    | cons v l => simpa [cut_single] using pref 1
  obtain ⟨T,v,loadBound⟩ := low
  have sym (i j) : unitWeight G i j = unitWeight G j i := by simp [unitWeight,G.graph.adj_comm]
  have h := tree_boundary (unitWeight G) sym T
  rw [v.2] at h
  simp [boundary,between] at h
  have w : T.cutWidth (cut G) ≤ b := by rw [funext (Lax113256Proofs.Cutwidth.boundary_eq G)]; exact h.trans loadBound
  have full : owned G T.leaves.toFinset = G.graph.edgeFinset := by rw [v.2]; simp [owned]
  rcases lift_tree G T v.1 b w with no|⟨E,valid,bound⟩
  · apply (empty _).elim
    rw [full,G.graph.edgeFinset_eq_empty] at no
    simp [no]
  · exact Or.inr ⟨E,full ▸ valid,bound.trans (by omega)⟩

private theorem neighbor_exists (v : Fin G.n) : ∃ u, G.graph.Adj v u :=
  Set.nonempty_of_ncard_ne_zero ((G.cubic v).trans_ne (by decide))

private def anchor (v : Fin G.n) : Sym2 (Fin G.n) := s(v,(neighbor_exists G v).choose)

private theorem anchor_mem (v : Fin G.n) : v ∈ anchor G v := Sym2.mem_mk_left _ _

private theorem anchor_edge (v : Fin G.n) : anchor G v ∈ G.graph.edgeSet :=
  G.graph.mem_edgeSet.mpr (neighbor_exists G v).choose_spec

private def anchored (A : Edges G) : Side G.n := Finset.univ.filter fun x => anchor G x ∈ A

private theorem anchored_balance (hn : 3 ≤ G.n)
    (T : BranchDecompositions.BinaryTree (Sym2 (Fin G.n)))
    (large : G.n ≤ 3*(anchored G T.leaves.toFinset).card) :
    ∃ A : Edges G, G.n ≤ 3*(anchored G A).card ∧ 3*(anchored G A).card ≤ 2*G.n ∧
      middleSize G.graph A ≤ T.cutWidth (middleSize G.graph) := by
  induction T with
  | leaf e =>
    let S := anchored G {e}
    have subset : S ⊆ e.toFinset := by
      intro v h
      have eq := Finset.mem_singleton.mp (Finset.mem_filter.mp h).2
      exact Sym2.mem_toFinset.mpr (eq ▸ anchor_mem G v)
    have atMost := Finset.card_le_card subset
    rw [Sym2.card_toFinset] at atMost
    refine ⟨{e},by simpa [BranchDecompositions.BinaryTree.leaves] using large,?_,le_rfl⟩
    change 3*S.card ≤ _
    split at atMost <;> omega
  | fork l r il ir =>
    let A := (l.fork r).leaves.toFinset
    by_cases h : 3*(anchored G A).card ≤ 2*G.n
    · exact ⟨A,large,h,le_max_left _ _⟩
    have union : anchored G A = anchored G l.leaves.toFinset ∪ anchored G r.leaves.toFinset := by
      ext v; simp [A,anchored,BranchDecompositions.BinaryTree.leaves]
    have both := Finset.card_union_le (anchored G l.leaves.toFinset) (anchored G r.leaves.toFinset)
    rw [← union] at both
    by_cases left : G.n ≤ 3*(anchored G l.leaves.toFinset).card
    · obtain ⟨B,s,b,w⟩ := il left
      exact ⟨B,s,b,w.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
    · obtain ⟨B,s,b,w⟩ := ir (by omega)
      exact ⟨B,s,b,w.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

private theorem anchor_crossing (A : Edges G) : cut G (anchored G A) ≤ 3*middleSize G.graph A := by
  let S := anchored G A
  have cover : crossings G S ⊆ (middle G A).biUnion (incident G S) := by
    intro e h
    obtain ⟨xl,yr,adj⟩ := (mem_cross G S).mp h
    have ax : anchor G e.1 ∈ A := (Finset.mem_filter.mp xl).2
    have ay : anchor G e.2 ∉ A := fun mem => yr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem⟩)
    let j := s(e.1,e.2)
    have edge : j ∈ G.graph.edgeSet := G.graph.mem_edgeSet.mpr adj
    apply Finset.mem_biUnion.mpr
    by_cases cutEdge : j ∈ A
    · refine ⟨e.2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩,Finset.mem_filter.mpr ⟨h,Or.inr rfl⟩⟩
      · exact ⟨j,edge,cutEdge,Sym2.mem_mk_right ..⟩
      · exact ⟨_,anchor_edge G _,ay,anchor_mem G _⟩
    · refine ⟨e.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩,Finset.mem_filter.mpr ⟨h,Or.inl rfl⟩⟩
      · exact ⟨_,anchor_edge G _,ax,anchor_mem G _⟩
      · exact ⟨j,edge,cutEdge,Sym2.mem_mk_left ..⟩
  calc
    _ = (crossings G S).card := (crossings_card G S).symm
    _ ≤ _ := (Finset.card_le_card cover).trans Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ middle G A, 3 := Finset.sum_le_sum fun v _ => incident_count G S v
    _ = _ := by simp [middle_card,Nat.mul_comm]

private theorem branch_lower (H D : ℕ) (hn : 3 ≤ G.n) (expand : Expands G H D) :
    H ≤ 27*D*branchwidth G.graph := by
  have edge : G.graph.edgeFinset.Nonempty :=
    let x : Fin G.n := ⟨0,by omega⟩
    ⟨_,G.graph.mem_edgeFinset.mpr (anchor_edge G x)⟩
  obtain ⟨t,vt,_⟩ := Lax113256Proofs.WeightedHierarchy.terminal_tree (fun _ _ : Sym2 (Fin G.n) => (0 : ℚ))
    (fun _ _ => le_rfl) (fun _ _ => rfl) _ edge
  have has : {k : ℕ | HasBranchwidthAtMost G.graph k}.Nonempty := ⟨_,Or.inr ⟨t,vt,le_rfl⟩⟩
  rcases Nat.sInf_mem has with empty | ⟨T,v,w⟩
  · obtain ⟨e,he⟩ := edge
    exfalso
    simpa [empty] using G.graph.mem_edgeFinset.mp he
  · have full : anchored G T.leaves.toFinset = Finset.univ := by
      ext x; simp [anchored,v.2,anchor_edge]
    obtain ⟨A,s,b,h⟩ := anchored_balance G hn T (by rw [full,Finset.card_univ,Fintype.card_fin]; omega)
    change T.cutWidth _ ≤ branchwidth G.graph at w
    have costs := (anchor_crossing G A).trans (Nat.mul_le_mul_left _ (h.trans w))
    have base := balanced_boundary (by omega : 2 ≤ G.n) expand s b
    calc
      _ ≤ _ := base.trans (Nat.mul_le_mul_left _ costs)
      _ = 27*D*branchwidth G.graph := by ring

/--
---
conclusion: Lax113256.LayoutBounds.edge_branchwidth
---
Assign each edge to an endpoint to lift the positive vertex hierarchy to an edge decomposition.
Conversely, select an incident edge for each vertex. A balanced subtree for these vertex weights
has a cut covered by the middle set, and each of its vertices covers at most 3 crossing edges.
-/
theorem edge_branchwidth : Estimates .branchwidth := by
  constructor
  · intro G b low
    simp only [scale,Parameter.value,Nat.cast_one,one_mul]
    exact_mod_cast branch_upper G b low
  · intro G H D hn _ hD size expand
    simp only [scale,Parameter.value,Nat.cast_one,mul_one]
    by_cases big : 3 ≤ G.n
    · have h := branch_lower G H D big expand
      exact_mod_cast (show H ≤ 1000*D*(branchwidth G.graph+1) by
        nlinarith only [h,Nat.zero_le D,Nat.zero_le (D*branchwidth G.graph)])
    · exact_mod_cast (show H ≤ 1000*D*(branchwidth G.graph+1) by
        nlinarith only [size,show G.n ≤ 2 by omega,hD,Nat.zero_le (D*branchwidth G.graph)])

end
end Lax113256Proofs.EdgeBranches
