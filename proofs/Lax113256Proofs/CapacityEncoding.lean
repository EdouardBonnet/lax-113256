import Lax113256Proofs.BitBlocks

namespace Lax113256Proofs.CapacityEncoding

open Lax641446.FiniteCuts Lax641446.GapReduction Lax113256Proofs.BitBlocks Lax113256Proofs.ThresholdArithmetic
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity
open Lax253009Proofs.RegisteredBridge

def popBlock (z : Word) := z.drop (2*header z+1)

theorem popBlock_fp : popBlock ∈ FP :=
  drop_fp (((UnaryFn.const 2).mul header_fp).add (UnaryFn.const 1)) id_mem_FP

@[simp] theorem popBlock_block (x t : Word) : popBlock (block x ++ t) = t := by
  rw [popBlock,header_block]
  have len : (block x).length = 2*x.length+1 := by simp [block]; omega
  rw [← len,List.drop_left]

def graphOrder (z : Word) := min (BinaryNat.fromBitsLE (payload z)) z.length

theorem graphOrder_fp : UnaryFn graphOrder := UnaryFn.fromBitsLE_min payload_fp (UnaryFn.length id_mem_FP)

private def row (J : Graph) (i : Fin J.n) := (List.finRange J.n).map (J.capacity i)

private def entries (J : Graph) := (List.finRange J.n).flatMap (row J)

private theorem graph_bits (J : Graph) : encodeGraph J = encodeNat J.n ++ (entries J).flatMap encodeRat := by
  simp [encodeGraph,entries,row,List.flatMap_assoc,List.flatMap_map,Function.comp_def]

theorem graphOrder_bits (J : Graph) : graphOrder (encodeGraph J) = J.n := by
  have count (l : List (Fin J.n)) : (l.flatMap (row J)).length = l.length*J.n := by
    induction l with
    | nil => simp
    | cons i l ih => simp [row,ih,Nat.succ_mul,Nat.add_comm]
  have cover (l : List ℚ) : l.length ≤ (l.flatMap encodeRat).length := by
    induction l with
    | nil => simp
    | cons q l ih => simp only [List.length_cons,List.flatMap_cons,List.length_append,encodeRat]; omega
  rw [graphOrder,graph_bits]
  simp only [encodeNat,payload_block,encodeNat_bits,BinaryNat.fromBitsLE_bits]
  apply min_eq_left
  have enough := cover (entries J)
  simp only [entries,count,List.length_finRange] at enough
  have := Nat.le_mul_self J.n
  simp only [List.length_append]
  change _ ≤ (block J.n.bits).length + ((List.finRange J.n).flatMap (row J) |>.flatMap encodeRat).length
  omega

def noSign (z : Word) := z.drop 1

def skipRat (z : Word) := popBlock (popBlock (noSign z))

private theorem noSign_fp : noSign ∈ FP := FiniteEncoding.drop_mem_FP id_mem_FP 1

private theorem skipRat_fp : skipRat ∈ FP := mem_FP_comp (mem_FP_comp noSign_fp popBlock_fp) popBlock_fp

private theorem skipRat_shrinks (z : Word) : (skipRat z).length ≤ z.length := by
  simp only [skipRat,popBlock,noSign,List.length_drop]; omega

private theorem noSign_rat (q : ℚ) (t : Word) :
    noSign (encodeRat q ++ t) = encodeNat q.num.natAbs ++ (encodeNat q.den ++ t) := by
  simp [noSign,encodeRat,List.append_assoc]

private theorem skipRat_rat (q : ℚ) (t : Word) : skipRat (encodeRat q ++ t) = t := by
  simp [skipRat,noSign_rat,encodeNat]

private theorem skip_list (qs : List ℚ) (t : Word) :
    skipRat^[qs.length] (qs.flatMap encodeRat ++ t) = t := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.length_cons,Function.iterate_succ_apply,List.flatMap_cons,List.append_assoc,skipRat_rat,ih]

def atCell (z : Word) (i : ℕ) := skipRat^[i] (popBlock z)

theorem atCell_fp {z : Word → Word} {i : Word → ℕ} (hz : z ∈ FP) (hi : UnaryFn i) :
    (fun x => atCell (z x) (i x)) ∈ FP := by
  have iter := iterate_mem_FP_of_step_le skipRat_fp (mem_FP_comp hz popBlock_fp) hi.mem_FP 0
    (fun z j _ => by rw [Function.iterate_succ_apply']; exact skipRat_shrinks _)
  simpa only [atCell,Function.comp_apply,List.length_replicate] using iter

/-- The row-major offset reaches the first bit of the requested rational. -/
theorem reaches_cell (J : Graph) (i j : Fin J.n) :
    ∃ t, atCell (encodeGraph J) (i.val*J.n+j.val) = encodeRat (J.capacity i j) ++ t := by
  let ids := List.finRange J.n
  have split (v : Fin J.n) : ids = ids.take v.val ++ v :: ids.drop (v.val+1) := by
    have full := List.take_append_drop (v.val+1) ids
    have ix : v.val < ids.length := by simpa [ids] using v.isLt
    rw [List.take_succ_eq_append_getElem ix,List.append_assoc] at full
    simpa [ids] using full.symm
  let before := (ids.take i.val).flatMap (row J) ++ (ids.take j.val).map (J.capacity i)
  let after := (ids.drop (j.val+1)).map (J.capacity i) ++ (ids.drop (i.val+1)).flatMap (row J)
  have elist : entries J = before ++ J.capacity i j :: after := by
    change ids.flatMap (row J) = _
    rw [split i]
    simp only [List.flatMap_append,List.flatMap_cons]
    have row_split : row J i = (ids.take j.val).map (J.capacity i) ++ J.capacity i j :: (ids.drop (j.val+1)).map (J.capacity i) := by
      change ids.map (J.capacity i) = _
      conv_lhs => rw [split j]
      simp
    simp only [row_split,List.append_assoc,List.cons_append,before,after]
  have count (l : List (Fin J.n)) : (l.flatMap (row J)).length = l.length*J.n := by
    induction l with
    | nil => simp
    | cons v l ih => simp [row,ih,Nat.succ_mul,Nat.add_comm]
  have len : before.length = i.val*J.n+j.val := by
    simp [before,count,ids]
  refine ⟨after.flatMap encodeRat,?_⟩
  rw [atCell,graph_bits,encodeNat,popBlock_block,elist,List.flatMap_append,List.flatMap_cons,← len,skip_list]

def numerator (z : Word) := payload (noSign z)

def denominator (z : Word) := payload (popBlock (noSign z))

theorem numerator_fp : numerator ∈ FP := mem_FP_comp noSign_fp payload_fp

theorem denominator_fp : denominator ∈ FP := mem_FP_comp (mem_FP_comp noSign_fp popBlock_fp) payload_fp

@[simp] theorem numerator_rat (q : ℚ) (t : Word) : numerator (encodeRat q ++ t) = q.num.natAbs.bits := by
  simp [numerator,noSign_rat,encodeNat,payload_block,encodeNat_bits]

@[simp] theorem denominator_rat (q : ℚ) (t : Word) : denominator (encodeRat q ++ t) = q.den.bits := by
  simp [denominator,noSign_rat,encodeNat,payload_block,encodeNat_bits]

end Lax113256Proofs.CapacityEncoding
