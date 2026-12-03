import Lax113256Proofs.IncidenceTable
import Lax113256Proofs.NumberedPorts

namespace Lax113256Proofs.RouteTest

open Lax113256.CubicWiring Lax113256.Hierarchies
open Lax113256Proofs.IncidenceTable Lax113256Proofs.IncidenceSlots Lax113256Proofs.WiringMatrix Lax113256Proofs.ThresholdArithmetic
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity

def sends (B : ℕ) (z : Word) (q i r j s : ℕ) : Prop :=
  (∃ t < mult B z i j, r = rowPrefix B z i j + t ∧ s = rowPrefix B z j i + t) ∨
  (i=j ∧ degree B z i ≤ r ∧ s = degree B z i + ((r-degree B z i+1) % (q-degree B z i)))

theorem sends_fp (B : ℕ) {z : Word → Word} {q i r j s : Word → ℕ}
    (hz : z ∈ FP) (hq : UnaryFn q) (hi : UnaryFn i) (hr : UnaryFn r) (hj : UnaryFn j) (hs : UnaryFn s) :
    FPPred fun t => sends B (z t) (q t) (i t) (r t) (j t) (s t) := by
  have offset := rowPrefix_fp B hz hi hj
  have back := rowPrefix_fp B hz hj hi
  have d := degree_fp B hz hi
  apply FPPred.or
  · apply any_fp (mult_fp B hz hi hj)
    exact (FPPred.eq hr.lift (offset.lift.add UnaryFn.index)).and (FPPred.eq hs.lift (back.lift.add UnaryFn.index))
  · exact (FPPred.eq hi hj).and ((FPPred.le d hr).and (FPPred.eq hs (d.add (((hr.sub d).add (UnaryFn.const 1)).mod (hq.sub d)))))

theorem spec (B : ℕ) (M : Multigraph) (bound : M.edgeCount ≤ (B : ℚ)*(M.n : ℚ)^2)
    (q : ℕ) (two : ∀ i, incidence M i + 2 ≤ q) (i j : Fin M.n) (r s : Fin q) :
    sends B M.bits q i r j s ↔ routing M q two (i,r) = (j,s) := by
  let a (i j : Fin M.n) := rowPrefix B M.bits i.val j.val
  have rank (i j : Fin M.n) (t : Fin (M.multiplicity i j)) :
      (used M q two i j t).val = a i j + t.val := by
    rw [used_val]; exact congrArg (· + t.val) (rowPrefix_M B M bound i j.val j.isLt.le).symm
  have rot (i : Fin M.n) (t : Fin (q-incidence M i)) :
      (idle M q two i (finRotate _ t)).val = incidence M i + (t.val+1)%(q-incidence M i) := by
    rw [idle_val,NumberedPorts.rotate_val]
  rw [sends,mult_M B M bound,degree_M B M bound]
  change ((∃ t < M.multiplicity i j, r.val=a i j+t ∧ s.val=a j i+t) ∨
    (i.val=j.val ∧ incidence M i ≤ r.val ∧ s.val=incidence M i+((r.val-incidence M i+1)%(q-incidence M i)))) ↔ _
  constructor
  · rintro (⟨t,ht,hr,hs⟩|⟨ij,le,hs⟩)
    · let e : Fin (M.multiplicity i j) := ⟨t,ht⟩
      obtain rfl : r = used M q two i j e := Fin.ext (hr.trans (rank _ _ e).symm)
      rw [routes_used]
      exact Prod.ext rfl (Fin.ext ((rank j i _).trans hs.symm))
    · obtain rfl : i=j := Fin.ext ij
      let t : Fin (q-incidence M i) := ⟨r.val-incidence M i,by have := r.isLt; omega⟩
      have hr : r = idle M q two i t := Fin.ext (by rw [idle_val]; dsimp [t]; omega)
      rw [hr,routes_idle]
      exact Prod.ext rfl (Fin.ext ((rot _ _).trans hs.symm))
  · intro eq
    rcases slots M q two i r with ⟨w,t,rfl⟩|⟨t,rfl⟩
    · rw [routes_used] at eq
      obtain rfl : w=j := congrArg Prod.fst eq
      exact Or.inl ⟨t.val,t.isLt,rank _ _ _,(congrArg Fin.val (congrArg Prod.snd eq)).symm.trans (rank _ _ _)⟩
    · rw [routes_idle] at eq
      obtain rfl : i=j := congrArg Prod.fst eq
      have dest := (congrArg Fin.val (congrArg Prod.snd eq)).symm.trans (rot _ _)
      refine Or.inr ⟨rfl,?_,?_⟩
      · rw [idle_val]; omega
      · simpa only [idle_val,Nat.add_sub_cancel_left] using dest

end Lax113256Proofs.RouteTest
