import Lax113256.LayoutThreshold
import Lax113256Proofs.Polytime
import Lax113256Proofs.ThresholdArithmetic
import Lax253009Proofs.RegisteredBridge.MultitapeTransducer
import Lax253009Proofs.RegisteredBridge.FiniteAlphabet

namespace Lax113256Proofs.LayoutThreshold

open Lax113256.WidthInstances Lax113256.LayoutParameters Lax113256.LayoutBounds
open Lax641446.GapReduction Lax113256Proofs.ThresholdArithmetic
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity
open Lax253009Proofs.RegisteredBridge

private def header (z : Word) := (runTrue z z.length).length

private theorem header_fp : UnaryFn header := by
  apply UnaryFn.length
  apply CobhamFP_subset_FP
  exact Cobham.runTrueFn (FP_subset_CobhamFP id_mem_FP) (FP_subset_CobhamFP id_mem_FP)

private theorem header_block (x t : Word) : header (block x ++ t) = x.length := by
  unfold header
  rw [runTrue_length (n := x.length)]
  · simp [block]
  · intro i hi
    rw [block,List.append_assoc,bitOf_append_left (by simpa using hi),bitOf_eq_getElem (by simpa using hi)]
    simp
  · rw [block,List.append_assoc,bitOf_append_right (by simp)]
    simp [bitOf]

private def payload (z : Word) := (z.drop (header z+1)).take (header z)

private theorem payload_fp : payload ∈ FP :=
  take_fp header_fp (drop_fp (header_fp.add (UnaryFn.const 1)) id_mem_FP)

private theorem payload_block (x t : Word) : payload (block x ++ t) = x := by
  rw [payload,header_block]
  simp [block,List.append_assoc,List.drop_append]

private def order (z : Word) := min (BinaryNat.fromBitsLE (payload z)) z.length

private theorem order_fp : UnaryFn order := UnaryFn.fromBitsLE_min payload_fp (UnaryFn.length id_mem_FP)

private def boundary (z : Word) := 2*header z+1+order z*order z

private theorem boundary_fp : UnaryFn boundary :=
  (((UnaryFn.const 2).mul header_fp).add (UnaryFn.const 1)).add (order_fp.mul order_fp)

private noncomputable def matrix (G : CubicGraph) : Word := by
  classical
  exact (List.finRange G.n).flatMap (fun u => (List.finRange G.n).map (fun v => decide (G.graph.Adj u v)))

private theorem matrix_length (G : CubicGraph) : (matrix G).length = G.n*G.n := by
  classical
  have rows (l : List (Fin G.n)) : (l.flatMap (fun u =>
      (List.finRange G.n).map (fun v => decide (G.graph.Adj u v)))).length = l.length*G.n := by
    induction l with
    | nil => simp
    | cons u l ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  unfold matrix
  rw [rows,List.length_finRange]

private theorem bits_eq (I : Lax113256.WidthInstances.Instance) :
    I.bits = encodeNat I.G.n ++ matrix I.G ++ encodeNat I.k := rfl

private theorem order_bits (I : Lax113256.WidthInstances.Instance) : order I.bits = I.G.n := by
  rw [order,bits_eq,List.append_assoc]
  simp only [encodeNat,payload_block,encodeNat_bits,BinaryNat.fromBitsLE_bits]
  apply min_eq_left
  simp only [List.length_append,matrix_length]
  have h : I.G.n ≤ I.G.n * I.G.n := Nat.le_mul_self _
  omega

private theorem boundary_bits (I : Lax113256.WidthInstances.Instance) :
    boundary I.bits = (encodeNat I.G.n ++ matrix I.G).length := by
  rw [boundary,order_bits,bits_eq,List.append_assoc]
  unfold encodeNat
  rw [header_block]
  simp [block,matrix_length]
  omega

private def coefficient : Parameter → Word → ℕ
  | .minimumLinearArrangement, z => max 1 (order z)
  | _, _ => 1

private theorem coefficient_fp (P : Parameter) : UnaryFn (coefficient P) := by
  cases P <;> first
    | change UnaryFn (fun _ => 1); exact UnaryFn.const 1
    | change UnaryFn (fun z => max 1 (order z)); exact (UnaryFn.const 1).max order_fp

private theorem coefficient_bits (P : Parameter) (I : Lax113256.WidthInstances.Instance) :
    coefficient P I.bits = scale P I.G := by cases P <;> simp [coefficient,scale,order_bits]

private theorem output_block_fp {f : Word → Word} (hf : f ∈ FP) : (fun z => block (f z)) ∈ FP :=
  Cobham.appendFn_mem_FP (UnaryFn.length hf).mem_FP (Cobham.appendFn_mem_FP (constFn_mem_FP [false]) hf)

private def rewriteThreshold (P : Parameter) (z : Word) : Word :=
  z.take (boundary z) ++ block (digits (coefficient P z) (coefficient P z) (payload (z.drop (boundary z))))

set_option maxHeartbeats 1600000 in
private theorem rewrite_fp (P : Parameter) : rewriteThreshold P ∈ FP := by
  have initial : (fun z : Word => z.take (boundary z)) ∈ FP := take_fp boundary_fp id_mem_FP
  have last : (fun z : Word => z.drop (boundary z)) ∈ FP := drop_fp boundary_fp id_mem_FP
  have fields : (fun z : Word => payload (z.drop (boundary z))) ∈ FP := mem_FP_comp last payload_fp
  let field (z : Word) := payload (z.drop (boundary z))
  have data : (fun z => digits (coefficient P z) (coefficient P z) (field z)) ∈ FP :=
    product_fp (a := coefficient P) (x := field) (coefficient_fp P) fields
  exact Cobham.appendFn_mem_FP (a := fun z : Word => z.take (boundary z))
    (b := fun z : Word => block (digits (coefficient P z) (coefficient P z) (field z))) initial (output_block_fp data)

private theorem rewrite_bits (P : Parameter) (I : Lax113256.WidthInstances.Instance) :
    rewriteThreshold P I.bits = (Lax113256.LayoutThreshold.output P I).bits := by
  rw [rewriteThreshold,coefficient_bits,boundary_bits,bits_eq,List.take_left,List.drop_left,bits_eq]
  change _ = encodeNat I.G.n ++ matrix I.G ++ encodeNat (scale P I.G * (I.k+1))
  have last (k : ℕ) : payload (encodeNat k) = k.bits := by
    simpa only [encodeNat,List.append_nil,encodeNat_bits] using payload_block (Computability.encodeNat k) []
  have positive : 0 < scale P I.G := by cases P <;> simp [scale]
  rw [last,digits_bits _ positive]
  simp only [encodeNat,encodeNat_bits,Nat.mul_add,Nat.mul_one]

/--
---
conclusion: Lax113256.LayoutThreshold.writer
---
Read the graph order from its length-prefixed binary header. Copy the header and its square matrix.
A single pass over the binary threshold computes the new value with a carry bounded by the graph
order or 1. The resulting finite-alphabet Turing machine composes with the graph reduction.
-/
theorem writer (P : Parameter) (R : Formula → Lax113256.WidthInstances.Instance)
    (time : Polytime encodeFormula Instance.bits R) :
    Polytime encodeFormula Instance.bits (fun F => Lax113256.LayoutThreshold.output P (R F)) := by
  obtain ⟨M⟩ := FP_registered_computer (rewrite_fp P)
  obtain ⟨N,_,finite⟩ := FiniteAlphabet.binary_computer M
  let T : Turing.TM2ComputableInPolyTime Instance.bits Instance.bits (Lax113256.LayoutThreshold.output P) :=
    { tm := N.tm
      inputAlphabet := N.inputAlphabet
      outputAlphabet := N.outputAlphabet
      time := N.time
      outputsFun I := by simpa only [id_eq,rewrite_bits] using N.outputsFun I.bits }
  exact Lax113256Proofs.Polytime.compose time ⟨T,finite⟩

end Lax113256Proofs.LayoutThreshold
