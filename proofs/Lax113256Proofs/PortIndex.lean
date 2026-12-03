import Lax113256Proofs.ColorWriter
import Lax113256Proofs.PortPairs
import Lax113256Proofs.WiringMatrix

namespace Lax113256Proofs.PortIndex

open Lax113256.PortExpanders Lax113256Proofs.ColorWriter Lax113256Proofs.PortPairs
open Lax113256Proofs.CapacityEncoding Lax113256Proofs.WiringMatrix Lax113256Proofs.ThresholdArithmetic
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
noncomputable section
open scoped Classical

def isPort (z : Word) (v : ℕ) := ((Finset.range (graphOrder z)).filter fun u => adj z v u).card = 2
def isLeft (z : Word) (v : ℕ) := isPort z v ∧ bitOf (run z) v = true
def before (z : Word) (a : ℕ) := ((Finset.range a).filter (isLeft z)).card

theorem port_fp {z : Word → Word} {v : Word → ℕ} (hz : z ∈ FP) (hv : UnaryFn v) :
    FPPred fun t => isPort (z t) (v t) :=
  FPPred.eq (count_fp (graphOrder_fp.comp hz) (adj_fp (mem_FP_comp pairFst_mem_FP hz) hv.lift UnaryFn.index)) (UnaryFn.const 2)

theorem left_fp {z : Word → Word} {v : Word → ℕ} (hz : z ∈ FP) (hv : UnaryFn v) :
    FPPred fun t => isLeft (z t) (v t) := (port_fp hz hv).and (read_fp (mem_FP_comp hz run_fp) hv)

theorem before_fp {z : Word → Word} {v : Word → ℕ} (hz : z ∈ FP) (hv : UnaryFn v) :
    UnaryFn fun t => before (z t) (v t) := count_fp hv (left_fp (mem_FP_comp pairFst_mem_FP hz) UnaryFn.index)

theorem port_spec (J : Gadget) (v : Fin J.n) : isPort J.bits v.val ↔ v ∈ ports J := by
  rw [isPort,graphOrder_gadget]
  change _ = 2 ↔ (J.graph.neighborSet v).ncard = 2
  rw [Set.ncard_eq_toFinset_card']
  suffices eq : (J.graph.neighborSet v).toFinset.card =
      ((Finset.range J.n).filter fun u => adj J.bits v u).card by rw [eq]
  apply Finset.card_bij (fun i _ => i.val)
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr a.isLt,(adj_gadget J v a).mpr (Set.mem_toFinset.mp ha)⟩
  · intro a _ b _ e; exact Fin.ext e
  · intro u hu
    obtain ⟨hi,edge⟩ := Finset.mem_filter.mp hu
    let a : Fin J.n := ⟨u,Finset.mem_range.mp hi⟩
    exact ⟨a,Set.mem_toFinset.mpr ((adj_gadget J v a).mp edge),rfl⟩

def ColorsAgree {J : Gadget} (P : Pairs J) :=
  ∀ v : Fin J.n, bitOf (run J.bits) v.val = true ↔ P.coloring v = 0

theorem canonical_colors (J : Gadget) (positive : 0 < J.n) (c : J.graph.Coloring (Fin 2))
    (A : ℕ) (expands : ∀ S : Set (Fin J.n), min S.ncard Sᶜ.ncard ≤ A*(Lax920634.EdgeExpansion.edgeBoundary J.graph S).ncard)
    (uniq : ∀ v ∈ ports J, (J.graph.neighborSet v ∩ ports J).ncard=1) :
    ColorsAgree (ofColor J ⟨PortColor.color J.graph ⟨0,positive⟩,PortColor.proper J.graph _ c A expands⟩ uniq) := by
  intro v
  change bitOf (run J.bits) v.val = true ↔ PortColor.color J.graph ⟨0,positive⟩ v = 0
  rw [run_spec J positive v]
  by_cases h : v ∈ PortColor.layer J.graph ⟨0,positive⟩ J.n <;> simp [PortColor.color,h]

variable {J : Gadget} (P : Pairs J)

theorem left_spec (hc : ColorsAgree P) (a : Fin J.n) : isLeft J.bits a ↔ ∃ r, P.L r=a := by
  rw [isLeft,port_spec,hc,P.covers]
  constructor
  · rintro ⟨h,ha⟩
    rcases h with h|⟨r,rfl⟩
    · exact h
    · rw [P.right_one] at ha; contradiction
  · rintro ⟨r,rfl⟩; exact ⟨Or.inl ⟨r,rfl⟩,P.left_zero r⟩

theorem at_right (r : Fin P.count) (a : Fin J.n) : isPort J.bits a ∧ J.graph.Adj (P.L r) a ↔ a=P.R r := by
  rw [port_spec,P.covers]
  constructor
  · rintro ⟨h,edge⟩
    rcases h with ⟨s,rfl⟩|⟨s,rfl⟩
    · have no := P.coloring.valid edge
      rw [P.left_zero,P.left_zero] at no; exact (no rfl).elim
    · exact congrArg P.R ((P.paired _ _).mp edge).symm
  · rintro rfl; exact ⟨Or.inr ⟨r,rfl⟩,(P.paired r r).mpr rfl⟩

private theorem before_card (hc : ColorsAgree P) {k : ℕ} (hk : k ≤ J.n) :
    before J.bits k = (Finset.univ.filter fun s : Fin P.count => (P.L s).val < k).card := by
  symm
  apply Finset.card_bij (fun r _ => (P.L r).val)
  · intro r h
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_filter.mp h).2,(left_spec P hc _).mpr ⟨r,rfl⟩⟩
  · intro a _ b _ h; exact P.L.injective (Fin.ext h)
  · intro u hu
    obtain ⟨hu,left⟩ := Finset.mem_filter.mp hu
    have lt := Finset.mem_range.mp hu
    let a : Fin J.n := ⟨u,lt.trans_le hk⟩
    obtain ⟨r,hr⟩ := (left_spec P hc a).mp left
    exact ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr ▸ lt⟩,congrArg Fin.val hr⟩

theorem rank (hc : ColorsAgree P) (mono : StrictMono P.L) (r : Fin P.count) : before J.bits (P.L r).val = r.val := by
  rw [before_card P hc (P.L r).isLt.le]
  have eq : (Finset.univ.filter fun s : Fin P.count => (P.L s).val < (P.L r).val) = Finset.Iio r := by
    ext s
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio]
    exact mono.lt_iff_lt
  rw [eq,Fin.card_Iio]

theorem count (P : Pairs J) (hc : ColorsAgree P) : before J.bits J.n = P.count := by
  rw [before_card P hc le_rfl]
  simp

end
end Lax113256Proofs.PortIndex
