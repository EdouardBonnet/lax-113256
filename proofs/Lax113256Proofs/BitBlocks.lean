import Lax113256Proofs.ThresholdArithmetic
import Lax641446.GapReduction

namespace Lax113256Proofs.BitBlocks

open Lax641446.GapReduction Lax113256Proofs.ThresholdArithmetic
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity
open Lax253009Proofs.RegisteredBridge

def header (z : Word) := (runTrue z z.length).length

theorem header_fp : UnaryFn header := by
  apply UnaryFn.length
  apply CobhamFP_subset_FP
  exact Cobham.runTrueFn (FP_subset_CobhamFP id_mem_FP) (FP_subset_CobhamFP id_mem_FP)

theorem header_block (x t : Word) : header (block x ++ t) = x.length := by
  unfold header
  rw [runTrue_length (n := x.length)]
  · simp [block]
  · intro i hi
    rw [block,List.append_assoc,bitOf_append_left (by simpa using hi),bitOf_eq_getElem (by simpa using hi)]
    simp
  · rw [block,List.append_assoc,bitOf_append_right (by simp)]
    simp [bitOf]

def payload (z : Word) := (z.drop (header z+1)).take (header z)

theorem payload_fp : payload ∈ FP :=
  take_fp header_fp (drop_fp (header_fp.add (UnaryFn.const 1)) id_mem_FP)

theorem payload_block (x t : Word) : payload (block x ++ t) = x := by
  rw [payload,header_block]
  simp [block,List.append_assoc,List.drop_append]

theorem output_block_fp {f : Word → Word} (hf : f ∈ FP) : (fun z => block (f z)) ∈ FP :=
  Cobham.appendFn_mem_FP (UnaryFn.length hf).mem_FP (Cobham.appendFn_mem_FP (constFn_mem_FP [false]) hf)

end Lax113256Proofs.BitBlocks
