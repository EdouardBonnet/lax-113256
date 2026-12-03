import Lax113256.CubicWiring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Rotate

namespace Lax113256Proofs.IncidenceSlots

open Lax113256.CubicWiring Lax113256.Hierarchies
noncomputable section

variable (M : Multigraph) (q : ℕ)

abbrev Row (i : Fin M.n) := ((j : Fin M.n) × Fin (M.multiplicity i j)) ⊕ Fin (q-incidence M i)

variable (two : ∀ i, incidence M i + 2 ≤ q)

/-- Successive intervals in the row enumerate the edges in neighbor order, with an unused suffix. -/
def row (i : Fin M.n) : Row M q i ≃ Fin q :=
  ((finSigmaFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).trans
    (finCongr (Nat.add_sub_of_le (by have := two i; unfold incidence at *; omega)))

private def labels : (Fin M.n × Fin q) ≃ ((i : Fin M.n) × Row M q i) where
  toFun p := ⟨p.1,(row M q two p.1).symm p.2⟩
  invFun p := (p.1,row M q two p.1 p.2)
  left_inv p := by simp
  right_inv p := by simp

private def swapEdge (p : (i : Fin M.n) × Row M q i) (forward : Bool) : (i : Fin M.n) × Row M q i :=
  match p with
  | ⟨i,.inl ⟨j,t⟩⟩ => ⟨j,.inl ⟨i,Fin.cast (M.symmetric i j) t⟩⟩
  | ⟨i,.inr t⟩ => ⟨i,.inr (if forward then finRotate _ t else (finRotate _).symm t)⟩

private def switch : Equiv.Perm ((i : Fin M.n) × Row M q i) where
  toFun p := swapEdge M q p true
  invFun p := swapEdge M q p false
  left_inv p := by
    rcases p with ⟨i,⟨j,t⟩|t⟩
    · simp [swapEdge]
    · simp only [swapEdge,Bool.false_eq_true,if_false,if_true,Equiv.symm_apply_apply]
  right_inv p := by
    rcases p with ⟨i,⟨j,t⟩|t⟩
    · simp [swapEdge]
    · simp only [swapEdge,Bool.false_eq_true,if_false,if_true,Equiv.apply_symm_apply]

/-- The left port of each slot is paired with the right port at its image. -/
def routing : Equiv.Perm (Fin M.n × Fin q) :=
  ((labels M q two).trans (switch M q)).trans (labels M q two).symm

def used (i j : Fin M.n) (t : Fin (M.multiplicity i j)) : Fin q := row M q two i (.inl ⟨j,t⟩)
def idle (i : Fin M.n) (t : Fin (q-incidence M i)) : Fin q := row M q two i (.inr t)

theorem used_val (i j : Fin M.n) (t : Fin (M.multiplicity i j)) :
    (used M q two i j t).val = (∑ a : Fin j.val, M.multiplicity i (Fin.castLE j.isLt.le a)) + t.val := by
  change (finSigmaFinEquiv ⟨j,t⟩ : Fin (incidence M i)).val = _
  exact finSigmaFinEquiv_apply _

theorem idle_val (i : Fin M.n) (t : Fin (q-incidence M i)) :
    (idle M q two i t).val = incidence M i + t.val := rfl

theorem routes_used (i j : Fin M.n) (t : Fin (M.multiplicity i j)) :
    routing M q two (i,used M q two i j t) = (j,used M q two j i (Fin.cast (M.symmetric i j) t)) := by
  simp [routing,labels,used,switch,swapEdge]

theorem routes_idle (i : Fin M.n) (t : Fin (q-incidence M i)) :
    routing M q two (i,idle M q two i t) = (i,idle M q two i (finRotate _ t)) := by
  simp [routing,labels,idle,switch,swapEdge]

theorem slots (i : Fin M.n) (r : Fin q) :
    (∃ j t, r = used M q two i j t) ∨ ∃ t, r = idle M q two i t := by
  obtain ⟨a,ha⟩ := (row M q two i).surjective r
  rcases a with ⟨j,t⟩|t
  · exact Or.inl ⟨j,t,ha.symm⟩
  · exact Or.inr ⟨t,ha.symm⟩

theorem deranges (p : Fin M.n × Fin q) : routing M q two p ≠ p := by
  obtain ⟨i,r⟩ := p
  rcases slots M q two i r with ⟨j,t,rfl⟩|⟨t,rfl⟩
  · rw [routes_used]; intro eq
    obtain rfl : j=i := congrArg Prod.fst eq
    exact (Nat.not_lt_zero t.val) (t.isLt.trans_eq (M.loopless _))
  · rw [routes_idle]; intro eq
    have h := (row M q two i).injective (congrArg Prod.snd eq)
    have fixed : finRotate _ t = t := Sum.inr.inj h
    have enough := two i
    have step := congrArg Fin.val fixed
    have := t.neZero
    rw [finRotate_apply,Fin.val_add,Fin.val_one',Nat.add_mod_mod] at step
    have ht := t.isLt
    by_cases h : t.val+1 < q-incidence M i
    · rw [Nat.mod_eq_of_lt h] at step; omega
    · have h' : t.val+1 = q-incidence M i := by omega
      rw [h',Nat.mod_self] at step; omega

theorem routed_count (i j : Fin M.n) (ne : i ≠ j) :
    ({r : Fin q | (routing M q two (i,r)).1 = j} : Set _).ncard = M.multiplicity i j := by
  let f := used M q two i j
  have seteq : {r : Fin q | (routing M q two (i,r)).1 = j} = f '' Set.univ := by
    ext r
    constructor
    · intro h
      rcases slots M q two i r with ⟨w,t,rfl⟩|⟨t,rfl⟩
      · change (routing M q two _).1 = j at h
        rw [routes_used] at h
        change w=j at h
        subst j
        exact ⟨t,Set.mem_univ _,rfl⟩
      · change (routing M q two _).1 = j at h
        rw [routes_idle] at h
        exact (ne h).elim
    · rintro ⟨t,_,rfl⟩
      change (routing M q two (i,used M q two i j t)).1 = j
      rw [routes_used]
  have inj : Function.Injective f := by
    intro a b h
    have e := Sum.inl.inj ((row M q two i).injective h)
    exact heq_iff_eq.mp (Sigma.mk.inj e).2
  rw [seteq,Set.ncard_image_of_injective _ inj,Set.ncard_univ,Nat.card_fin]

end
end Lax113256Proofs.IncidenceSlots
