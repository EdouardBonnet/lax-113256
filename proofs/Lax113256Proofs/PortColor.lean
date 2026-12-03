import Lax113256Proofs.PortPairs

namespace Lax113256Proofs.PortColor

open Lax113256.PortExpanders Lax920634.EdgeExpansion
noncomputable section
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

def nbr (s : Finset (Fin n)) := Finset.univ.filter (fun v => ∃ u ∈ s, G.Adj u v)

@[simp] theorem mem_nbr (s : Finset (Fin n)) (v : Fin n) :
    v ∈ nbr G s ↔ ∃ u ∈ s, G.Adj u v := by simp [nbr]

def grow (s : Finset (Fin n)) := s ∪ nbr G (nbr G s)

def layer (v : Fin n) : ℕ → Finset (Fin n)
  | 0 => {v}
  | k+1 => grow G (layer v k)

theorem fixed (v : Fin n) : grow G (layer G v n) = layer G v n := by
  have inc (k : ℕ) : layer G v k ⊆ layer G v (k+1) := Finset.subset_union_left
  have advance (k : ℕ) (h : layer G v (k+1) = layer G v k) :
      layer G v (k+2) = layer G v (k+1) := congrArg (grow G) h
  have alt (k : ℕ) : k+1 ≤ (layer G v k).card ∨ layer G v (k+1) = layer G v k := by
    induction k with
    | zero => left; simp [layer]
    | succ k ih =>
      by_cases h : layer G v (k+1) = layer G v k
      · exact Or.inr (advance k h)
      · have strict := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inc k,Ne.symm h⟩)
        exact Or.inl (by have := ih.resolve_right h; omega)
  have bound := (layer G v n).card_le_univ
  rw [Fintype.card_fin] at bound
  exact (alt n).resolve_left (by omega)

private theorem root_mem (v : Fin n) (k : ℕ) : v ∈ layer G v k := by
  induction k with
  | zero => simp [layer]
  | succ _ ih => exact Finset.mem_union_left _ ih

private theorem pure (c : G.Coloring (Fin 2)) (v : Fin n) (k : ℕ) :
    ∀ u ∈ layer G v k, c u = c v := by
  have two : ∀ a b d : Fin 2, a ≠ b → b ≠ d → a = d := by decide
  induction k with
  | zero =>
    intro u h
    obtain rfl : u=v := by simpa [layer] using h
    rfl
  | succ k ih =>
    intro u h
    rcases Finset.mem_union.mp h with h|h
    · exact ih u h
    · obtain ⟨x,hx,xu⟩ := (mem_nbr G _ _).mp h
      obtain ⟨y,hy,yx⟩ := (mem_nbr G _ _).mp hx
      exact (two _ _ _ (c.valid xu.symm) (c.valid yx.symm)).trans (ih y hy)

def color (v u : Fin n) : Fin 2 := if u ∈ layer G v n then 0 else 1

/-- The even layers and their neighbors exhaust every vertex of an expanding bipartite graph. -/
theorem proper (v : Fin n) (c : G.Coloring (Fin 2)) (A : ℕ)
    (expands : ∀ S : Set (Fin n), min S.ncard Sᶜ.ncard ≤ A*(edgeBoundary G S).ncard) :
    ∀ {x y}, G.Adj x y → color G v x ≠ color G v y := by
  let E := layer G v n
  let N := nbr G E
  let B := E∪N
  have dis : Disjoint E N := by
    apply Finset.disjoint_left.mpr
    rintro u he hn
    obtain ⟨t,ht,tu⟩ := (mem_nbr G _ _).mp hn
    exact c.valid tu ((pure G c v n _ ht).trans (pure G c v n _ he).symm)
  have back {x y} (hx : x ∈ N) (e : G.Adj x y) : y ∈ E := by
    have h : y ∈ grow G E := Finset.mem_union_right _ ((mem_nbr G _ _).mpr ⟨x,hx,e⟩)
    rwa [show grow G E=E from fixed G v] at h
  have closed {x y} (hx : x ∈ B) (e : G.Adj x y) : y ∈ B := by
    rcases Finset.mem_union.mp hx with he|hn
    · exact Finset.mem_union_right _ ((mem_nbr G _ _).mpr ⟨x,he,e⟩)
    · exact Finset.mem_union_left _ (back hn e)
  have edge : edgeBoundary G (B : Set _) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y⟩ ⟨hx,hy,e⟩; exact hy (closed hx e)
  have nonempty : 0 < (B : Set (Fin n)).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨v,Finset.mem_union_left _ (root_mem G v n)⟩
  have h := expands (B : Set _)
  rw [edge,Set.ncard_empty,Nat.mul_zero] at h
  have empty : (B : Set (Fin n))ᶜ = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
  have all (u : Fin n) : u ∈ B := by
    by_contra hn
    have hc : u ∈ (B : Set _)ᶜ := hn
    rw [empty] at hc
    exact hc
  intro x y xy
  by_cases hx : x ∈ E
  · have hy : y ∉ E := fun h => Finset.disjoint_left.mp dis h ((mem_nbr G _ _).mpr ⟨x,hx,xy⟩)
    simp [color,show x∈layer G v n from hx,show y∉layer G v n from hy]
  · have hy := back ((Finset.mem_union.mp (all x)).resolve_left hx) xy
    simp [color,show x∉layer G v n from hx,show y∈layer G v n from hy]

end
end Lax113256Proofs.PortColor
