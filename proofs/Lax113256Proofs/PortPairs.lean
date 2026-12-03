import Lax113256.PortExpanders
import Mathlib.Data.Finset.Sort

namespace Lax113256Proofs.PortPairs

open Lax113256.PortExpanders
noncomputable section
open scoped Classical

structure Pairs (J : Gadget) where
  count : ℕ
  L : Fin count ↪ Fin J.n
  R : Fin count ↪ Fin J.n
  coloring : J.graph.Coloring (Fin 2)
  left_zero : ∀ r, coloring (L r) = 0
  right_one : ∀ r, coloring (R r) = 1
  covers : ports J = Set.range L ∪ Set.range R
  paired : ∀ r s, J.graph.Adj (L r) (R s) ↔ r = s

theorem Pairs.separate {J : Gadget} (P : Pairs J) (r s : Fin P.count) : P.L r ≠ P.R s := by
  intro eq
  have en := congrArg P.coloring eq
  rw [P.left_zero,P.right_one] at en
  exact Fin.zero_ne_one en

theorem Pairs.number_ports {J : Gadget} (P : Pairs J) : (ports J).ncard = 2*P.count := by
  have dis : Disjoint (Set.range P.L) (Set.range P.R) := Set.disjoint_left.mpr
    fun x ⟨r,hr⟩ ⟨s,hs⟩ => (P.separate r s) (hr.trans hs.symm)
  rw [P.covers,Set.ncard_union_eq dis,Set.ncard_range_of_injective P.L.injective,Set.ncard_range_of_injective P.R.injective,Nat.card_fin]
  omega

/-- Enumerate the degree-2 vertices of color 0 in increasing order. Each has a unique opposite port. -/
def ofColor (J : Gadget) (c : J.graph.Coloring (Fin 2))
    (unique : ∀ v ∈ ports J, (J.graph.neighborSet v ∩ ports J).ncard = 1) : Pairs J := by
  let zero := Finset.univ.filter (fun v : Fin J.n => v ∈ ports J ∧ c v = 0)
  let left (r : Fin zero.card) := ((zero.orderIsoOfFin rfl) r).val
  have zeros (r : Fin zero.card) : left r ∈ ports J ∧ c (left r) = 0 := by
    exact (Finset.mem_filter.mp ((zero.orderIsoOfFin rfl) r).property).2
  have linj : Function.Injective left := fun _ _ h => (zero.orderIsoOfFin rfl).injective (Subtype.ext h)
  have unique' (v : Fin J.n) (hv : v ∈ ports J) : ∃! w, J.graph.Adj v w ∧ w ∈ ports J := by
    obtain ⟨w,eq⟩ := Set.ncard_eq_one.mp (unique v hv)
    have rel (a : Fin J.n) : (J.graph.Adj v a ∧ a ∈ ports J) ↔ a = w := by
      change a ∈ J.graph.neighborSet v ∩ ports J ↔ _
      rw [eq]; rfl
    exact ⟨w,(rel w).mpr rfl,fun a ha => (rel a).mp ha⟩
  let right (r : Fin zero.card) := (unique' (left r) (zeros r).1).choose
  have rightSpec (r) : (J.graph.Adj (left r) (right r) ∧ right r ∈ ports J) ∧
      ∀ a, J.graph.Adj (left r) a ∧ a ∈ ports J → a = right r := (unique' _ (zeros r).1).choose_spec
  have one (r) : c (right r) = 1 := by
    have h := c.valid (rightSpec r).1.1
    rw [(zeros r).2] at h
    have cases : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
    exact (cases _).resolve_left (Ne.symm h)
  have rinj : Function.Injective right := by
    intro a b h
    apply linj
    apply (unique' (right a) (rightSpec a).1.2).unique
    · exact ⟨(rightSpec a).1.1.symm,(zeros a).1⟩
    · exact ⟨h ▸ (rightSpec b).1.1.symm,(zeros b).1⟩
  have leftIndex (v : Fin J.n) (hv : v ∈ ports J) (z : c v = 0) : ∃ r, left r = v := by
    have mem : v ∈ zero := by simp [zero,hv,z]
    obtain ⟨r,hr⟩ := (zero.orderIsoOfFin rfl).surjective ⟨v,mem⟩
    exact ⟨r,congrArg Subtype.val hr⟩
  refine ⟨zero.card,⟨left,linj⟩,⟨right,rinj⟩,c,fun r => (zeros r).2,one,?_,?_⟩
  · ext v
    constructor
    · intro hv
      by_cases z : c v = 0
      · exact Or.inl (leftIndex v hv z)
      · obtain ⟨u,⟨hu,pu⟩,_⟩ := unique' v hv
        have cz := c.valid hu
        have opposite : ∀ a b : Fin 2, a ≠ 0 → a ≠ b → b = 0 := by decide
        have cu := opposite _ _ z cz
        obtain ⟨r,rfl⟩ := leftIndex u pu cu
        exact Or.inr ⟨r,((rightSpec r).2 _ ⟨hu.symm,hv⟩).symm⟩
    · rintro (⟨r,rfl⟩|⟨r,rfl⟩)
      · exact (zeros r).1
      · exact (rightSpec r).1.2
  · intro r s
    constructor
    · intro h
      exact (rinj ((rightSpec r).2 _ ⟨h,(rightSpec s).1.2⟩)).symm
    · rintro rfl; exact (rightSpec r).1.1

theorem ofColor_mono (J : Gadget) (c : J.graph.Coloring (Fin 2))
    (unique : ∀ v ∈ ports J, (J.graph.neighborSet v ∩ ports J).ncard = 1) :
    StrictMono (ofColor J c unique).L := by
  let zero := Finset.univ.filter (fun v : Fin J.n => v ∈ ports J ∧ c v = 0)
  exact (zero.orderEmbOfFin rfl).strictMono

end
end Lax113256Proofs.PortPairs
