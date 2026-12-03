import Lax113256Proofs.PortCycles
import Lax920634.ExplicitExpansion
import Lax920634.ConstructionSize
import Lax920634Proofs.Family
import Lax920634Proofs.Relabel
import Mathlib.Logic.Equiv.Fin.Rotate

namespace Lax113256Proofs.NumberedPorts

open Lax113256.PortExpanders Lax113256Proofs.PortCycles Lax920634.EdgeExpansion
open Lax920634.ZigZagConstruction Lax920634.GraphEncoding Lax920634.SeedSearch
open Lax920634Proofs

attribute [local irreducible] Lax920634.SeedSearch.seedDegree Lax920634.SeedSearch.poweringExponent

noncomputable section

def matching (k : ℕ) : Equiv.Perm (Fin (order k)) :=
  ((Family.numbering k).symm.trans (Function.Involutive.toPerm (Family.portRotation k)
    (SeedGraph.finBase.data k).property)).trans (Family.numbering k)

theorem matching_val (k : ℕ) (u : Fin (order k)) : (matching k u).val = matchingNeighbor k u.val :=
  (Family.matchingNeighbor_eq _ _).symm

theorem matching_symm (k : ℕ) (u : Fin (order k)) : (matching k).symm u = matching k u := rfl

attribute [local irreducible] Lax920634.ZigZagConstruction.degree

def steps (k : ℕ) : Fin 3 → Equiv.Perm (Fin (order k)) := ![finRotate _,matching k,Equiv.refl _]

theorem rotate_val {m : ℕ} (u : Fin m) : (finRotate m u).val = (u.val+1)%m := by
  haveI := u.neZero
  rw [finRotate_apply,Fin.val_add]
  simp [Fin.val_one',Nat.add_mod_mod]

private theorem supported {m : ℕ} (μ : Equiv.Perm (Fin m)) (u v : Fin m)
    (h : (u.val+1=v.val ∨ μ u = v) ∨ (v.val+1=u.val ∨ μ v=u)) :
    ∃ i, (mate ![finRotate m,μ,Equiv.refl _] (u,i)).1 = v := by
  have forward {x y : Fin m} (e : x.val+1 = y.val) : finRotate _ x = y := by
    apply Fin.ext
    rw [rotate_val,e,Nat.mod_eq_of_lt y.isLt]
  rcases h with (e|e)|(e|e)
  · refine ⟨2,?_⟩
    simp only [mate,show ¬reserved (2 : Fin 8) by decide,show left (2 : Fin 8) by decide,if_false,if_true]
    exact forward e
  · refine ⟨4,?_⟩
    simp only [mate,show ¬reserved (4 : Fin 8) by decide,show left (4 : Fin 8) by decide,if_false,if_true]
    exact e
  · refine ⟨5,?_⟩
    simp only [mate,show ¬reserved (5 : Fin 8) by decide,show ¬left (5 : Fin 8) by decide,if_false,if_true]
    exact (finRotate _).symm_apply_eq.mpr (forward e).symm
  · refine ⟨7,?_⟩
    simp only [mate,show ¬reserved (7 : Fin 8) by decide,show ¬left (7 : Fin 8) by decide,if_false,if_true]
    exact μ.symm_apply_eq.mpr e.symm

private theorem supports (k : ℕ) (u v : Fin (order k))
    (h : (Lax920634.ZigZagConstruction.graph k).Adj u v) : ∃ i, (mate (steps k) (u,i)).1 = v := by
  apply supported (matching k)
  change _ ∧ (((_ ∧ _) ∨ _) ∨ ((_ ∧ _) ∨ _)) at h
  rcases h.2 with (⟨_,e⟩|e)|(⟨_,e⟩|e)
  · exact Or.inl (Or.inl e)
  · exact Or.inl (Or.inr (Fin.ext ((matching_val k u).trans e.symm)))
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Fin.ext ((matching_val k v).trans e.symm)))

def label (k : ℕ) : Fin (order k*8) ≃ Cloud (order k) := finProdFinEquiv.symm

def gadget (b : ℕ) : Gadget :=
  let k := selectedLevel (b+2)
  ⟨order k*8, (network (steps k)).comap (label k)⟩

def sizeConstant := 4*8*(2*Lax920634.ZigZagConstruction.degree*seedDegree^4)
def inverseExpansion := 8*(9*(8*Lax920634.ZigZagConstruction.degree)+1)

theorem constants_pos : 0 < sizeConstant ∧ 0 < inverseExpansion := by
  have hd : 0 < Lax920634.ZigZagConstruction.degree := Nat.lt_of_lt_of_le (by decide : 0 < 4) Tower.degree_ge_four
  have hseed : 0 < seedDegree := by unfold seedDegree; positivity
  exact ⟨by dsimp [sizeConstant]; positivity,by simp [inverseExpansion]⟩

private theorem pre_count {U V : Type} [Fintype U] [Fintype V] (e : U ≃ V) (s : Set V) :
    (e ⁻¹' s).ncard = s.ncard := Set.ncard_preimage_of_injective_subset_range e.injective (by simp [e.surjective.range_eq])

theorem port_spec (b : ℕ) (hb : 0 < b) :
    let F := gadget b
    F.n ≤ sizeConstant*b ∧ F.graph.IsBipartite ∧
    (∀ v, (F.graph.neighborSet v).ncard = 2 ∨ (F.graph.neighborSet v).ncard = 3) ∧
    (∀ v ∈ ports F, (F.graph.neighborSet v ∩ ports F).ncard = 1) ∧
    2*(b+2) ≤ (ports F).ncard ∧
    ∀ S : Set (Fin F.n), min S.ncard Sᶜ.ncard ≤ inverseExpansion*(edgeBoundary F.graph S).ncard := by
  let k := selectedLevel (b+2)
  let n := order k
  let e := label k
  let G := network (steps k)
  let F : Gadget := ⟨n*8,G.comap e⟩
  dsimp only [gadget]
  have size := Lax920634.ConstructionSize.size_bounds (b+2)
  change b+2 ≤ n ∧ n ≤ (2*Lax920634.ZigZagConstruction.degree*seedDegree^4)*(b+2+1) at size
  have dn (u : Fin (n*8)) : (F.graph.neighborSet u).ncard = if reserved (e u).2 then 2 else 3 :=
    (pre_count e (G.neighborSet (e u))).trans (PortCycles.degree _ _)
  have portSet : ports F = e ⁻¹' sites := by
    ext u
    change (F.graph.neighborSet u).ncard = 2 ↔ reserved (e u).2
    rw [dn u]; by_cases h : reserved (e u).2 <;> simp [h]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change n*8 ≤ sizeConstant*b
    have h4 : b+2+1 ≤ 4*b := by omega
    have hn := size.2.trans (Nat.mul_le_mul_left _ h4)
    dsimp [sizeConstant]; nlinarith only [hn]
  · obtain ⟨col,hcol⟩ := PortCycles.bipartite (steps k)
    exact ⟨fun u => col (e u),fun {u v} adj => hcol adj⟩
  · intro u; change (F.graph.neighborSet u).ncard = 2 ∨ _; rw [dn u]; split <;> simp
  · intro u hu
    change u ∈ ports F at hu
    change (F.graph.neighborSet u ∩ ports F).ncard = 1
    rw [portSet] at hu ⊢
    exact (pre_count e (G.neighborSet (e u) ∩ sites)).trans (site_degree _ _ hu)
  · change _ ≤ (ports F).ncard; rw [portSet,pre_count,sites_card]; omega
  · intro S
    have opposite : (edgeBoundary F.graph Sᶜ).ncard = (edgeBoundary F.graph S).ncard := by
      have swap : Prod.swap '' edgeBoundary F.graph S = edgeBoundary F.graph Sᶜ := by
        ext p
        constructor
        · rintro ⟨q,hq,rfl⟩; exact ⟨hq.2.1,by simpa using hq.1,hq.2.2.symm⟩
        · intro hp
          exact ⟨p.swap,⟨by simpa using hp.2.1,hp.1,hp.2.2.symm⟩,rfl⟩
      rw [← swap,Set.ncard_image_of_injective _ Prod.swap_injective]
    change min S.ncard Sᶜ.ncard ≤ inverseExpansion*(edgeBoundary F.graph S).ncard
    have add := Set.ncard_add_ncard_compl S
    change _ = Nat.card (Fin (n*8)) at add
    rw [Nat.card_fin] at add
    have half (T : Set (Fin (n*8))) (small : 2*T.ncard ≤ n*8) :
        T.ncard ≤ inverseExpansion*(edgeBoundary F.graph T).ncard := by
      have eq := Set.ncard_image_of_injective T e.injective
      have hd := Tower.degree_ge_four
      have ex := Lax920634.ExplicitExpansion.expansion k
      have ex' : HasEdgeExpansionAtLeast (Lax920634.ZigZagConstruction.graph k) (1/((8*Lax920634.ZigZagConstruction.degree : ℕ):ℚ)) := by
        simpa only [Nat.cast_mul,Nat.cast_ofNat] using ex
      have h := small_side (steps k) _ (8*Lax920634.ZigZagConstruction.degree) (by omega) ex'
        (supports k) (e '' T) (eq ▸ small)
      rw [eq] at h
      change _ ≤ _*(edgeBoundary (G.comap e) T).ncard
      rwa [Relabel.boundary_card_comap]
    by_cases le : S.ncard ≤ Sᶜ.ncard
    · rw [min_eq_left le]; exact half S (by omega)
    · rw [min_eq_right (by omega)]
      exact opposite ▸ half Sᶜ (by omega)

end
end Lax113256Proofs.NumberedPorts
