import Lax113256.LayoutParameters
import Mathlib.Tactic

namespace Lax113256Proofs.CutMatchings

open Lax113256.WidthInstances Lax113256.Hierarchies Lax113256.LayoutParameters
open Lax528502.MimWidth Lax920634.EdgeExpansion
open scoped Classical

noncomputable section

variable (G : CubicGraph) (S : Side G.n)

abbrev Edge (G : CubicGraph) := Fin G.n × Fin G.n

def crossings : Finset (Edge G) := (S ×ˢ (Finset.univ \ S)).filter (fun e => G.graph.Adj e.1 e.2)

theorem mem_cross {e : Edge G} : e ∈ crossings G S ↔ e.1 ∈ S ∧ e.2 ∉ S ∧ G.graph.Adj e.1 e.2 := by
  simp [crossings,and_assoc]

theorem crossings_card : (crossings G S).card = cut G S := by
  have e : edgeBoundary G.graph (S : Set _) = (crossings G S : Set _) := by
    ext e
    simp [edgeBoundary,mem_cross]
  rw [cut,e,Set.ncard_coe_finset]

private def neighbors (v : Fin G.n) := (G.graph.neighborSet v).toFinset

private theorem neighbor_count (v : Fin G.n) : (neighbors G v).card = 3 := by
  simpa only [neighbors,Set.toFinset_card,Set.ncard_eq_toFinset_card'] using G.cubic v

private def close (v : Fin G.n) := insert v (neighbors G v)

private theorem close_count (v : Fin G.n) : (close G v).card ≤ 4 := by
  exact (Finset.card_insert_le _ _).trans (by rw [neighbor_count])

private theorem close_symm (u v : Fin G.n) : u ∈ close G v ↔ v ∈ close G u := by
  simp only [close,neighbors,Finset.mem_insert,Set.mem_toFinset,SimpleGraph.mem_neighborSet]
  rw [eq_comm,G.graph.adj_comm]

def incident (v : Fin G.n) := (crossings G S).filter (fun e => e.1 = v ∨ e.2 = v)

theorem incident_count (v : Fin G.n) : (incident G S v).card ≤ 3 := by
  rw [← neighbor_count G v]
  have details {e : Edge G} (h : e ∈ incident G S v) :=
    And.intro ((mem_cross G S).mp (Finset.mem_filter.mp h).1) (Finset.mem_filter.mp h).2
  by_cases vs : v ∈ S
  · have left {e : Edge G} (h : e ∈ incident G S v) : e.1 = v :=
      (details h).2.resolve_right (fun r => (details h).1.2.1 (r ▸ vs))
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro e h
      change e.2 ∈ (G.graph.neighborSet v).toFinset
      rw [Set.mem_toFinset,← left h]
      exact (details h).1.2.2
    · intro e he f hf eq
      exact Prod.ext ((left he).trans (left hf).symm) eq
  · have right {e : Edge G} (h : e ∈ incident G S v) : e.2 = v :=
      (details h).2.resolve_left (fun r => vs (r ▸ (details h).1.1))
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro e h
      change e.1 ∈ (G.graph.neighborSet v).toFinset
      rw [Set.mem_toFinset,← right h]
      exact (details h).1.2.2.symm
    · intro e he f hf eq
      exact Prod.ext eq ((right he).trans (right hf).symm)

private def conflicts (e : Edge G) := ((close G e.1) ∪ (close G e.2)).biUnion (incident G S)

private theorem conflict_count (e : Edge G) : (conflicts G S e).card ≤ 24 := by
  let U := close G e.1 ∪ close G e.2
  have hu : U.card ≤ 8 := (Finset.card_union_le _ _).trans (Nat.add_le_add (close_count G _) (close_count G _))
  calc
    _ ≤ ∑ v ∈ U, (incident G S v).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ U, 3 := Finset.sum_le_sum fun v _ => incident_count G S v
    _ ≤ _ := by simp; omega

private theorem conflict_mem {e f : Edge G} (hf : f ∈ crossings G S) :
    f ∈ conflicts G S e ↔ f.1 ∈ close G e.1 ∨ f.1 ∈ close G e.2 ∨
      f.2 ∈ close G e.1 ∨ f.2 ∈ close G e.2 := by
  simp [conflicts,incident,hf]
  aesop

private theorem conflict_sym {e f : Edge G} (he : e ∈ crossings G S) (hf : f ∈ crossings G S) :
    f ∈ conflicts G S e ↔ e ∈ conflicts G S f := by
  rw [conflict_mem G S hf,conflict_mem G S he]
  simp only [close_symm G f.1 e.1,close_symm G f.1 e.2,close_symm G f.2 e.1,close_symm G f.2 e.2]
  tauto

/-- Each selected edge excludes at most 24 remaining crossing edges. -/
private theorem select (E : Finset (Edge G)) (sub : E ⊆ crossings G S) :
    ∃ M ⊆ E, E.card ≤ 24*M.card ∧
      ∀ e ∈ M, ∀ f ∈ M, e ≠ f → f ∉ conflicts G S e := by
  induction E using Finset.strongInductionOn
  rename_i E ih
  
  by_cases empty : E = ∅
  · subst E
    exact ⟨∅,Finset.Subset.rfl,by simp,by simp⟩
  obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  let R := E \ conflicts G S e
  have self : e ∈ conflicts G S e := (conflict_mem G S (sub he)).mpr (Or.inl (by simp [close]))
  have re : e ∉ R := fun h => (Finset.mem_sdiff.mp h).2 self
  have subset : R ⊆ E := Finset.sdiff_subset
  have strict : R ⊂ E := Finset.ssubset_iff_subset_ne.mpr ⟨subset,fun eq => re (eq ▸ he)⟩
  obtain ⟨M,Msub,card,sep⟩ := ih R strict (subset.trans sub)
  have em : e ∉ M := fun h => re (Msub h)
  refine ⟨insert e M,Finset.insert_subset he (Msub.trans subset),?_,?_⟩
  · rw [Finset.card_insert_of_notMem em]
    have hsum := Finset.card_sdiff_add_card_inter E (conflicts G S e)
    have small := (Finset.card_le_card (Finset.inter_subset_right (s₁ := E) (s₂ := conflicts G S e))).trans (conflict_count G S e)
    change R.card+_ = _ at hsum
    omega
  · intro i hi j hj ij
    by_cases ei : i = e
    · subst i
      have jm := (Finset.mem_insert.mp hj).resolve_left ij.symm
      exact (Finset.mem_sdiff.mp (Msub jm)).2
    · have im := (Finset.mem_insert.mp hi).resolve_left ei
      by_cases ej : j = e
      · subst j
        exact fun bad => (Finset.mem_sdiff.mp (Msub im)).2
          ((conflict_sym G S (sub he) (sub (subset (Msub im)))).mpr bad)
      · exact sep i im j ((Finset.mem_insert.mp hj).resolve_left ej) ij

theorem whole_matching :
    ∃ M : Finset (Edge G), cut G S ≤ 24*M.card ∧ InducedMatching G.graph S M ∧
      ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬G.graph.Adj e.1 f.1 ∧ ¬G.graph.Adj e.2 f.2 := by
  obtain ⟨M,sub,card,sep⟩ := select G S (crossings G S) Finset.Subset.rfl
  rw [crossings_card] at card
  have details {e : Edge G} (he : e ∈ M) := (mem_cross G S).mp (sub he)
  have clear {e f : Edge G} (he : e ∈ M) (hf : f ∈ M) (ef : e ≠ f) :=
    mt (conflict_mem G S (e := e) (sub hf)).mpr (sep e he f hf ef)
  refine ⟨M,card,⟨fun e he => ⟨(details he).1,(details he).2.1⟩,?_⟩,?_⟩
  · intro e he f hf
    by_cases eq : e = f
    · subst f
      simp [(details he).2.2]
    · simp only [eq,iff_false]
      exact fun adj => clear he hf eq (Or.inr (Or.inr (Or.inl (Finset.mem_insert_of_mem
        (by simpa [neighbors] using adj)))))
  · intro e he f hf ef
    exact ⟨fun adj => clear he hf ef (Or.inl (Finset.mem_insert_of_mem (by simpa [neighbors] using adj))),
      fun adj => clear he hf ef (Or.inr (Or.inr (Or.inr (Finset.mem_insert_of_mem (by simpa [neighbors] using adj)))))⟩

theorem sim_lower : cut G S ≤ 24 * cutSim G S := by
  obtain ⟨M,card,ind,whole⟩ := whole_matching G S
  exact card.trans (Nat.mul_le_mul_left _ (Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ M,ind,whole⟩)))

theorem sim_le_mim : cutSim G S ≤ cutMim G.graph S := by
  apply Finset.sup_le
  intro M h
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2.1⟩)

theorem mim_upper : cutMim G.graph S ≤ cut G S := by
  rw [← crossings_card]
  apply Finset.sup_le
  intro M hm
  have h : InducedMatching G.graph S M := (Finset.mem_filter.mp hm).2
  apply Finset.card_le_card
  intro e he
  exact (mem_cross G S).mpr ⟨(h.sides _ he).1,(h.sides _ he).2,(h.induced e he e he).mpr rfl⟩

theorem rank_lower : cut G S ≤ 24 * Lax183560.CutRank.cutRank G.graph S := by
  obtain ⟨M,bound,ind,_⟩ := whole_matching G S
  let A : Matrix {x // x ∈ S} {x // x ∉ S} (ZMod 2) := fun u v => if G.graph.Adj u.val v.val then 1 else 0
  let left (e : M) : {x // x ∈ S} := ⟨e.val.1,(ind.sides _ e.property).1⟩
  let right (e : M) : {x // x ∉ S} := ⟨e.val.2,(ind.sides _ e.property).2⟩
  have identity : A.submatrix left right = 1 := by
    ext i j
    change (if G.graph.Adj i.val.1 j.val.2 then (1 : ZMod 2) else 0) = (1 : Matrix M M (ZMod 2)) i j
    rw [ind.induced _ i.property _ j.property,Matrix.one_apply]
    by_cases eq : i = j
    · subst j; simp
    · rw [if_neg eq,if_neg (fun h => eq (Subtype.ext h))]
  have rank := A.rank_submatrix_le left right
  rw [identity,Matrix.rank_one,Fintype.card_coe] at rank
  exact bound.trans (Nat.mul_le_mul_left 24 rank)

theorem rank_upper : Lax183560.CutRank.cutRank G.graph S ≤ cut G S := by
  let A : Matrix {x // x ∈ S} {x // x ∉ S} (ZMod 2) := fun u v => if G.graph.Adj u.val v.val then 1 else 0
  let left (e : crossings G S) : {x // x ∈ S} := ⟨e.val.1,((mem_cross G S).mp e.property).1⟩
  let rows := (crossings G S).attach.image left
  have small : rows.card ≤ cut G S := Finset.card_image_le.trans (by simp [crossings_card])
  apply (A.rank_le_card_of_support_subset rows _).trans small
  rw [Function.support_subset_iff']
  intro i hi
  funext j
  have no : ¬G.graph.Adj i.val j.val := by
    intro adj
    let e : crossings G S := ⟨(i.val,j.val),(mem_cross G S).mpr ⟨i.property,j.property,adj⟩⟩
    exact hi (Finset.mem_image.mpr ⟨e,Finset.mem_attach _ _,rfl⟩)
  simp [A,Matrix.row,no]

private def hood (X : Side G.n) := (Finset.univ \ S).filter fun v => ∃ u ∈ X, G.graph.Adj u v

theorem hood_upper : hoodCount G S ≤ 2 ^ cut G S := by
  let N := (crossings G S).image Prod.snd
  have cover : S.powerset.image (hood G S) ⊆ N.powerset := by
    intro Y hY
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hY
    apply Finset.mem_powerset.mpr
    intro v hv
    obtain ⟨out,u,h,adj⟩ := Finset.mem_filter.mp hv
    have cross := (mem_cross G S (e := (u,v))).mpr ⟨Finset.mem_powerset.mp hX h,(Finset.mem_sdiff.mp out).2,adj⟩
    exact Finset.mem_image.mpr ⟨(u,v),cross,rfl⟩
  have smaller : N.card ≤ cut G S := Finset.card_image_le.trans (crossings_card G S).le
  change (S.powerset.image (hood G S)).card ≤ _
  exact (Finset.card_le_card cover).trans (by rw [Finset.card_powerset]; exact Nat.pow_le_pow_right (by decide) smaller)

theorem matching_hood (M : Finset (Edge G)) (ind : InducedMatching G.graph S M) :
    2^M.card ≤ hoodCount G S := by
  let H (I : Finset (Edge G)) := hood G S (I.image Prod.fst)
  have recovers {I : Finset (Edge G)} (sub : I ⊆ M) (e : Edge G) (he : e ∈ M) :
      e.2 ∈ H I ↔ e ∈ I := by
    constructor
    · intro h
      obtain ⟨_,u,hu,adj⟩ := Finset.mem_filter.mp h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hu
      exact (ind.induced _ (sub hj) _ he).mp adj ▸ hj
    · intro h
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(ind.sides _ he).2⟩,
        e.1,Finset.mem_image_of_mem _ h,(ind.induced _ he _ he).mpr rfl⟩
  rw [← Finset.card_powerset]
  apply Finset.card_le_card_of_injOn (t := S.powerset.image (hood G S)) H
  · intro I h
    apply Finset.mem_image.mpr
    refine ⟨I.image Prod.fst,Finset.mem_powerset.mpr ?_,rfl⟩
    intro u hu
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hu
    exact (ind.sides _ (Finset.mem_powerset.mp h he)).1
  · intro I hI J hJ eq
    have i := Finset.mem_powerset.mp hI
    have j := Finset.mem_powerset.mp hJ
    ext e
    by_cases he : e ∈ M
    · rw [← recovers i e he,← recovers j e he,eq]
    · exact iff_of_false (fun a => he (i a)) (fun a => he (j a))

end
end Lax113256Proofs.CutMatchings
