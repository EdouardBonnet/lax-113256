import Lax113256.CubicAssembly
import Mathlib.Tactic

namespace Lax113256Proofs.FiberRounding

open Lax920634.EdgeExpansion
open scoped Classical
noncomputable section

variable {n l : ℕ}

def fiber (S : Finset (Fin n × Fin l)) (u : Fin n) := Finset.univ.filter fun a => (u,a) ∈ S

def whole (U : Finset (Fin n)) : Finset (Fin n × Fin l) := U ×ˢ Finset.univ

def majority (S : Finset (Fin n × Fin l)) := Finset.univ.filter fun u => l ≤ 2*(fiber S u).card

def flips (S T : Finset (Fin n × Fin l)) := (S \ T) ∪ (T \ S)

private theorem count_fibers (S : Finset (Fin n × Fin l)) : S.card = ∑ i, (fiber S i).card := by
  classical
  calc
    _ = ∑ p : Fin n × Fin l, if p ∈ S then 1 else 0 := by simp
    _ = _ := by simp only [Fintype.sum_prod_type,fiber,Finset.card_filter]

private theorem flip_count (S : Finset (Fin n × Fin l)) (i : Fin n) :
    (fiber (flips S (whole (majority S))) i).card = min (fiber S i).card (l-(fiber S i).card) := by
  classical
  have size : (fiber S i).card ≤ l := by simpa using Finset.card_le_univ (fiber S i)
  have hm : i ∈ majority S ↔ l ≤ 2*(fiber S i).card := by simp [majority]
  by_cases m : l ≤ 2*(fiber S i).card
  · have eq : fiber (flips S (whole (majority S))) i = Finset.univ \ fiber S i := by
      ext a; simp [fiber,flips,whole,hm.mpr m]
    rw [eq,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,min_eq_right (by omega)]
  · have eq : fiber (flips S (whole (majority S))) i = fiber S i := by
      ext a; simp [fiber,flips,whole,hm.not.mpr m]
    rw [eq,min_eq_left (by omega)]

theorem size_bounds (S T : Finset (Fin n × Fin l)) :
    S.card ≤ T.card+(flips S T).card ∧ T.card ≤ S.card+(flips S T).card := by
  have lhs : S ⊆ T ∪ flips S T := by intro p hp; by_cases ht : p∈T <;> simp [flips,hp,ht]
  have rhs : T ⊆ S ∪ flips S T := by intro p hp; by_cases hs : p∈S <;> simp [flips,hp,hs]
  exact ⟨(Finset.card_le_card lhs).trans (Finset.card_union_le _ _),(Finset.card_le_card rhs).trans (Finset.card_union_le _ _)⟩

/-- Expansion inside the disjoint copies pays for all changed vertices. -/
theorem moved_bound (F : SimpleGraph (Fin l)) (G : SimpleGraph (Fin n × Fin l)) (A : ℕ)
    (inside : ∀ (i : Fin n) a b, F.Adj a b → G.Adj (i,a) (i,b))
    (expands : ∀ T : Set (Fin l), min T.ncard Tᶜ.ncard ≤ A*(edgeBoundary F T).ncard)
    (S : Finset (Fin n × Fin l)) :
    (flips S (whole (majority S))).card ≤ A*(edgeBoundary G (S : Set _)).ncard := by
  classical
  let edges (i : Fin n) := (edgeBoundary F ((fiber S i : Finset _) : Set _)).toFinset
  have per (i : Fin n) : (fiber (flips S (whole (majority S))) i).card ≤ A*(edges i).card := by
    rw [flip_count]
    have h := expands ((fiber S i : Finset _) : Set _)
    rw [Set.ncard_compl,Set.ncard_coe_finset,Nat.card_fin] at h
    rwa [← Set.ncard_eq_toFinset_card' (edgeBoundary F ((fiber S i : Finset _) : Set _))]
  let all := Finset.univ.sigma edges
  have inj : Function.Injective (fun (p : (i : Fin n) × (Fin l × Fin l)) => ((p.1,p.2.1),(p.1,p.2.2))) := by
    intro p q heq
    obtain ⟨i,a,b⟩ := p; obtain ⟨j,c,d⟩ := q
    simp only [Prod.mk.injEq] at heq
    obtain ⟨⟨rfl,rfl⟩,_,rfl⟩ := heq; rfl
  have cover : all.image (fun p => ((p.1,p.2.1),(p.1,p.2.2))) ⊆ (edgeBoundary G (S : Set _)).toFinset := by
    intro x hx
    obtain ⟨⟨i,a,b⟩,hp,rfl⟩ := Finset.mem_image.mp hx
    have h : (a,b) ∈ edgeBoundary F ((fiber S i : Finset _) : Set _) := by simpa [all,edges] using hp
    exact Set.mem_toFinset.mpr ⟨(Finset.mem_filter.mp h.1).2,fun h' => h.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩),inside i a b h.2.2⟩
  have bound := Finset.card_le_card cover
  rw [Finset.card_image_of_injective _ inj,Finset.card_sigma,← Set.ncard_eq_toFinset_card'] at bound
  rw [count_fibers]
  exact (Finset.sum_le_sum (fun i _ => per i)).trans (by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ bound)

def external (G : SimpleGraph (Fin n × Fin l)) (T : Finset (Fin n × Fin l)) :=
  (edgeBoundary G (T : Set _)).toFinset.filter fun p => p.1.1 ≠ p.2.1

/-- The external edges form a matching. Every rounded crossing that disappears can be
charged injectively to a changed endpoint. -/
theorem external_bound (G : SimpleGraph (Fin n × Fin l))
    (unique : ∀ p q r : Fin n × Fin l, G.Adj p q → G.Adj p r → p.1 ≠ q.1 → p.1 ≠ r.1 → q = r)
    (S T : Finset (Fin n × Fin l)) :
    (external G T).card ≤ (edgeBoundary G (S : Set _)).ncard+(flips S T).card := by
  classical
  let good := (external G T).filter fun e => e.1 ∈ S ∧ e.2 ∉ S
  let bad := external G T \ good
  have contained : good ⊆ (edgeBoundary G (S : Set _)).toFinset := by
    intro e he
    obtain ⟨hT,hS⟩ := Finset.mem_filter.mp he
    exact Set.mem_toFinset.mpr ⟨hS.1,hS.2,(Set.mem_toFinset.mp (Finset.mem_filter.mp hT).1).2.2⟩
  have hgood := Finset.card_le_card contained
  rw [← Set.ncard_eq_toFinset_card'] at hgood
  let endpoint (e : (Fin n × Fin l) × (Fin n × Fin l)) := if e.1 ∉ S then e.1 else e.2
  have data (e) (he : e ∈ bad) : e.1 ∈ T ∧ e.2 ∉ T ∧ G.Adj e.1 e.2 ∧ e.1.1 ≠ e.2.1 ∧ ¬(e.1 ∈ S ∧ e.2 ∉ S) := by
    obtain ⟨hT,hg⟩ := Finset.mem_sdiff.mp he
    obtain ⟨b,neq⟩ := Finset.mem_filter.mp hT
    obtain ⟨a,c,d⟩ := Set.mem_toFinset.mp b
    exact ⟨a,c,d,neq,fun h => hg (Finset.mem_filter.mpr ⟨hT,h⟩)⟩
  have moved : bad.image endpoint ⊆ flips S T := by
    intro p hp; obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨u,v,_,_,no⟩ := data e he
    by_cases h : e.1 ∈ S
    · have hv : e.2 ∈ S := by tauto
      simp [endpoint,h,flips,hv,v]
    · simp [endpoint,h,flips,u]
  have one : Set.InjOn endpoint (bad : Set _) := by
    intro e he f hf eq
    obtain ⟨eT,ex,ea,en,_⟩ := data e he
    obtain ⟨fT,fx,fa,fn',_⟩ := data f hf
    by_cases x : e.1 ∈ S <;> by_cases y : f.1 ∈ S <;> simp [endpoint,x,y] at eq
    · refine Prod.ext ?_ eq
      exact unique e.2 _ _ ea.symm (eq.symm ▸ fa.symm) en.symm (eq.symm ▸ fn'.symm)
    · exact (ex (eq ▸ fT)).elim
    · exact (fx (eq ▸ eT)).elim
    · refine Prod.ext eq ?_
      exact unique e.1 _ _ ea (eq.symm ▸ fa) en (eq.symm ▸ fn')
  have hbad := Finset.card_le_card moved
  rw [Finset.card_image_of_injOn one] at hbad
  have hg : good ⊆ external G T := Finset.filter_subset _ _
  have partition := Finset.card_sdiff_add_card_eq_card hg
  change bad.card+good.card = _ at partition
  omega

end
end Lax113256Proofs.FiberRounding
