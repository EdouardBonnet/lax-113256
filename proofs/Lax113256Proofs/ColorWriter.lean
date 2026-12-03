import Lax113256Proofs.WiringMatrix
import Lax113256Proofs.PortColor

namespace Lax113256Proofs.ColorWriter

open Lax113256.PortExpanders Lax113256Proofs.CapacityEncoding Lax113256Proofs.WiringMatrix
open Lax113256Proofs.ThresholdArithmetic Lax113256Proofs.PortColor
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity Lax323828Proofs.RegisteredBridge
noncomputable section
open scoped Classical

def neighbor (z x : Word) (v : ℕ) := ∃ i < graphOrder z, bitOf x i = true ∧ adj z i v

private theorem neighbor_fp {z x : Word → Word} {v : Word → ℕ} (hz : z ∈ FP) (hx : x ∈ FP) (hv : UnaryFn v) :
    FPPred fun t => neighbor (z t) (x t) (v t) := by
  apply any_fp (graphOrder_fp.comp hz)
  exact (read_fp (mem_FP_comp pairFst_mem_FP hx) UnaryFn.index).and
    (adj_fp (mem_FP_comp pairFst_mem_FP hz) UnaryFn.index hv.lift)

def nbBits (z x : Word) := (List.range (graphOrder z)).map fun v => decide (neighbor z x v)

private theorem nb_fp {z x : Word → Word} (hz : z ∈ FP) (hx : x ∈ FP) : (fun t => nbBits (z t) (x t)) ∈ FP := by
  apply indicator_fp (graphOrder_fp.comp hz)
  exact neighbor_fp (mem_FP_comp pairFst_mem_FP hz) (mem_FP_comp pairFst_mem_FP hx) UnaryFn.index

def expand (z x : Word) := (List.range (graphOrder z)).map fun v =>
  decide (bitOf x v = true ∨ neighbor z (nbBits z x) v)

private theorem expand_fp {z x : Word → Word} (hz : z ∈ FP) (hx : x ∈ FP) : (fun t => expand (z t) (x t)) ∈ FP := by
  apply indicator_fp (p := fun t v => bitOf (x t) v = true ∨ neighbor (z t) (nbBits (z t) (x t)) v) (graphOrder_fp.comp hz)
  exact (read_fp (mem_FP_comp pairFst_mem_FP hx) UnaryFn.index).or
    (neighbor_fp (mem_FP_comp pairFst_mem_FP hz) (mem_FP_comp pairFst_mem_FP (nb_fp hz hx)) UnaryFn.index)

def seed (z : Word) := (List.range (graphOrder z)).map fun i => decide (i=0)
def run (z : Word) := (expand z)^[graphOrder z] (seed z)

theorem run_fp : run ∈ FP := by
  let step (t : Word) := pair (pairFst t) (expand (pairFst t) (pairSnd t))
  let init (z : Word) := pair z (seed z)
  have update : step ∈ FP := Cobham.pairFn_mem_FP pairFst_mem_FP (expand_fp pairFst_mem_FP pairSnd_mem_FP)
  have st : seed ∈ FP := indicator_fp (p := fun _ i => i=0) graphOrder_fp (FPPred.eq UnaryFn.index (UnaryFn.const 0))
  have initial : init ∈ FP := Cobham.pairFn_mem_FP id_mem_FP st
  have trace (z : Word) (k : ℕ) : step^[k] (init z) = pair z ((expand z)^[k] (seed z)) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply',ih,step,pairFst_pair,pairSnd_pair]
  have len (z : Word) (k : ℕ) : ((expand z)^[k] (seed z)).length = graphOrder z := by
    cases k <;> simp [Function.iterate_succ_apply',seed,expand]
  have time := iterate_mem_FP_of_step_le update initial graphOrder_fp.mem_FP 0
    (fun z k _ => by simp only [trace,pair_length,len,Nat.add_zero,le_refl])
  apply mem_FP_of_eq (mem_FP_comp time pairSnd_mem_FP)
  intro z; simp [Function.comp_apply,List.length_replicate,trace,run]

theorem flag (n : ℕ) (p : ℕ → Prop) [DecidablePred p] {i : ℕ} (hi : i < n) :
    bitOf ((List.range n).map fun j => decide (p j)) i = true ↔ p i := by
  rw [bitOf_eq_getElem (by simpa using hi)]
  simp

def Represents (J : Gadget) (x : Word) (S : Finset (Fin J.n)) := ∀ v : Fin J.n, bitOf x v.val = true ↔ v ∈ S

private theorem neighbor_spec {J : Gadget} {x : Word} {S : Finset (Fin J.n)} (h : Represents J x S) (v : Fin J.n) :
    neighbor J.bits x v ↔ v ∈ nbr J.graph S := by
  rw [neighbor,graphOrder_gadget,mem_nbr]
  constructor
  · rintro ⟨a,ha,mem,edge⟩
    let u : Fin J.n := ⟨a,ha⟩
    exact ⟨u,(h u).mp mem,(adj_gadget J u v).mp edge⟩
  · rintro ⟨u,hu,edge⟩
    exact ⟨u.val,u.isLt,(h u).mpr hu,(adj_gadget J u v).mpr edge⟩

private theorem expand_spec {J : Gadget} {x : Word} {S : Finset (Fin J.n)} (h : Represents J x S) :
    Represents J (expand J.bits x) (grow J.graph S) := by
  have hn : Represents J (nbBits J.bits x) (nbr J.graph S) := by
    intro v; rw [nbBits,graphOrder_gadget,flag _ _ v.isLt]; exact neighbor_spec h v
  intro v
  rw [expand,graphOrder_gadget,flag _ (fun t => bitOf x t = true ∨ neighbor J.bits (nbBits J.bits x) t) v.isLt,grow,Finset.mem_union,h v,neighbor_spec hn]

theorem run_spec (J : Gadget) (positive : 0 < J.n) :
    Represents J (run J.bits) (layer J.graph ⟨0,positive⟩ J.n) := by
  have ok (k : ℕ) : Represents J ((expand J.bits)^[k] (seed J.bits)) (layer J.graph ⟨0,positive⟩ k) := by
    induction k with
    | zero =>
      intro v
      simp only [Function.iterate_zero_apply,seed,graphOrder_gadget,flag _ (fun t => t = 0) v.isLt,layer,Finset.mem_singleton]
      constructor
      · intro eq; apply Fin.ext; exact eq
      · rintro rfl; rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact expand_spec ih
  simpa only [run,graphOrder_gadget] using ok J.n

end
end Lax113256Proofs.ColorWriter
