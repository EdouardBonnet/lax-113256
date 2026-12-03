import Lax113256.PortExpanders
import Lax113256Proofs.CapacityEncoding
import Lax323828Proofs.PCPFoundation.Classes.P.BoundedQuant
import Lax323828Proofs.RegisteredBridge.MultitapeTransducer

namespace Lax113256Proofs.WiringMatrix

open Lax113256.PortExpanders Lax641446.GapReduction Lax113256Proofs.CapacityEncoding
open Lax113256Proofs.BitBlocks Lax113256Proofs.ThresholdArithmetic
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity Lax323828Proofs.RegisteredBridge
noncomputable section
open scoped Classical

theorem read_fp {z : Word → Word} {i : Word → ℕ} (hz : z ∈ FP) (hi : UnaryFn i) :
    FPPred fun t => bitOf (z t) (i t) = true := head_true_fp (drop_fp hi hz)

theorem any_fp {p : Word → ℕ → Prop} {n : Word → ℕ} (hn : UnaryFn n)
    (h : FPPred fun t => p (pairFst t) (pairSnd t).length) :
    FPPred fun z => ∃ i < n z, p z i := by
  apply (FPPred.exists_lt hn h).of_iff
  intro z; simp

theorem indicator_fp {p : Word → ℕ → Prop} [∀ z i, Decidable (p z i)] {n : Word → ℕ} (hn : UnaryFn n)
    (h : FPPred fun t => p (pairFst t) (pairSnd t).length) :
    (fun z => (List.range (n z)).map fun i => decide (p z i)) ∈ FP := by
  exact bitwise_mem_FP hn.mem_FP h.flag_mem_FP (by intro z i; simp)

theorem sum_fp {a : Word → ℕ → ℕ} {n : Word → ℕ} (hn : UnaryFn n)
    (h : UnaryFn fun t => a (pairFst t) (pairSnd t).length) :
    UnaryFn fun z => ∑ i ∈ Finset.range (n z), a z i := by
  apply (hn.sum h).of_eq
  intro z; simp

theorem count_fp {p : Word → ℕ → Prop} {n : Word → ℕ} (hn : UnaryFn n)
    (h : FPPred fun t => p (pairFst t) (pairSnd t).length) :
    UnaryFn fun z => ((Finset.range (n z)).filter (p z)).card := by
  apply (hn.count h).of_eq
  intro z; simp

theorem max_fp {a : Word → ℕ → ℕ} {n : Word → ℕ} (hn : UnaryFn n)
    (h : UnaryFn fun t => a (pairFst t) (pairSnd t).length) :
    UnaryFn fun z => (Finset.range (n z)).sup (a z) := by
  apply (hn.bmax h).of_eq
  intro z; simp

private def row (J : Gadget) (i : Fin J.n) := (List.finRange J.n).map fun j => decide (J.graph.Adj i j)

private theorem length_rows (J : Gadget) (l : List (Fin J.n)) : (l.flatMap (row J)).length = l.length*J.n := by
  induction l with
  | nil => simp
  | cons x l ih => simp [row,ih,Nat.succ_mul,Nat.add_comm]

theorem graphOrder_gadget (J : Gadget) : graphOrder J.bits = J.n := by
  change min (BinaryNat.fromBitsLE (payload (encodeNat J.n ++ (List.finRange J.n).flatMap (row J)))) _ = _
  simp only [encodeNat,payload_block,encodeNat_bits,BinaryNat.fromBitsLE_bits]
  apply min_eq_left
  change J.n ≤ (encodeNat J.n ++ (List.finRange J.n).flatMap (row J)).length
  rw [List.length_append,length_rows,List.length_finRange]
  have := Nat.le_mul_self J.n
  omega

def adj (z : Word) (i j : ℕ) : Prop := bitOf (popBlock z) (i*graphOrder z+j) = true

theorem adj_fp {z : Word → Word} {i j : Word → ℕ} (hz : z ∈ FP) (hi : UnaryFn i) (hj : UnaryFn j) :
    FPPred fun t => adj (z t) (i t) (j t) :=
  read_fp (mem_FP_comp hz popBlock_fp) ((hi.mul (graphOrder_fp.comp hz)).add hj)

theorem adj_gadget (J : Gadget) (i j : Fin J.n) : adj J.bits i j ↔ J.graph.Adj i j := by
  rw [adj,graphOrder_gadget]
  let ids := List.finRange J.n
  have pop : popBlock J.bits = ids.flatMap (row J) := popBlock_block _ _
  have split : ids = ids.take i.val ++ i :: ids.drop (i.val+1) := by
    have eq := List.take_append_drop (i.val+1) ids
    have ix : i.val < ids.length := by simp [ids]
    rw [List.take_succ_eq_append_getElem ix,List.append_assoc] at eq
    simpa [ids] using eq.symm
  rw [pop]
  conv_lhs => rw [split,List.flatMap_append,List.flatMap_cons]
  have le : ((ids.take i.val).flatMap (row J)).length = i.val*J.n := by rw [length_rows,List.length_take]; simp [ids]
  rw [bitOf_append_right (by omega),le,Nat.add_sub_cancel_left]
  have rowlen : (row J i).length = J.n := by simp [row]
  have hj : j.val < (row J i).length := j.isLt.trans_eq rowlen.symm
  rw [bitOf_append_left hj,bitOf_eq_getElem hj]
  simp [row]

end
end Lax113256Proofs.WiringMatrix
