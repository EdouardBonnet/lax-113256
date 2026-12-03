import Lax113256Proofs.WiringMatrix
import Lax113256Proofs.IncidenceSlots

namespace Lax113256Proofs.IncidenceTable

open Lax113256.Hierarchies Lax113256.CubicWiring Lax641446.GapReduction
open Lax113256Proofs.CapacityEncoding Lax113256Proofs.WiringMatrix Lax113256Proofs.BitBlocks Lax113256Proofs.ThresholdArithmetic
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity Lax323828Proofs.RegisteredBridge
noncomputable section
open scoped Classical

private def rows (M : Multigraph) (i : Fin M.n) := (List.finRange M.n).map (M.multiplicity i)
private def vals (M : Multigraph) := (List.finRange M.n).flatMap (rows M)

private theorem bits (M : Multigraph) : M.bits = encodeNat M.n ++ (vals M).flatMap encodeNat := by
  simp [Multigraph.bits,vals,rows,List.flatMap_assoc,List.flatMap_map]

private theorem row_len (M : Multigraph) (l : List (Fin M.n)) : (l.flatMap (rows M)).length = l.length*M.n := by
  induction l with
  | nil => simp
  | cons x l ih => simp [rows,ih,Nat.succ_mul,Nat.add_comm]

theorem order_M (M : Multigraph) : graphOrder M.bits = M.n := by
  rw [graphOrder,bits]
  simp only [encodeNat,payload_block,encodeNat_bits,BinaryNat.fromBitsLE_bits]
  apply min_eq_left
  have enough (l : List ℕ) : l.length ≤ (l.flatMap encodeNat).length := by
    induction l with
    | nil => simp
    | cons x l ih =>
      have pos : 0 < (encodeNat x).length := by simp [encodeNat,block]
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  have le := enough (vals M)
  have length : (vals M).length=M.n*M.n := by rw [vals,row_len,List.length_finRange]
  rw [length] at le
  rw [List.length_append]
  exact ((Nat.le_mul_self _).trans le).trans (Nat.le_add_left _ _)

private def field (z : Word) (i : ℕ) := popBlock^[i] (popBlock z)

private theorem field_fp {z : Word → Word} {i : Word → ℕ} (hz : z ∈ FP) (hi : UnaryFn i) :
    (fun t => field (z t) (i t)) ∈ FP := by
  have iter := iterate_mem_FP_of_step_le popBlock_fp (mem_FP_comp hz popBlock_fp) hi.mem_FP 0
    (fun z k _ => by rw [Function.iterate_succ_apply']; simp [popBlock,List.length_drop])
  simpa only [field,Function.comp_apply,List.length_replicate] using iter

private theorem skip (l : List ℕ) (t : Word) : popBlock^[l.length] (l.flatMap encodeNat ++ t) = t := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.length_cons,Function.iterate_succ_apply,List.flatMap_cons,List.append_assoc,encodeNat,popBlock_block,ih]

private theorem field_value (M : Multigraph) (i j : Fin M.n) :
    ∃ t, field M.bits (i.val*M.n+j.val) = encodeNat (M.multiplicity i j) ++ t := by
  let ids := List.finRange M.n
  have split (v : Fin M.n) : ids = ids.take v.val ++ v :: ids.drop (v.val+1) := by
    have eq := List.take_append_drop (v.val+1) ids
    have ix : v.val < ids.length := by simp [ids]
    rw [List.take_succ_eq_append_getElem ix,List.append_assoc] at eq
    simpa [ids] using eq.symm
  let before := (ids.take i.val).flatMap (rows M) ++ (ids.take j.val).map (M.multiplicity i)
  let after := (ids.drop (j.val+1)).map (M.multiplicity i) ++ (ids.drop (i.val+1)).flatMap (rows M)
  have all : vals M = before ++ M.multiplicity i j :: after := by
    change ids.flatMap (rows M) = _
    rw [split i]
    simp only [List.flatMap_append,List.flatMap_cons]
    have eq : rows M i = (ids.take j.val).map (M.multiplicity i) ++ M.multiplicity i j :: (ids.drop (j.val+1)).map (M.multiplicity i) := by
      change ids.map _ = _
      conv_lhs => rw [split j]
      simp
    simp only [eq,List.append_assoc,List.cons_append,before,after]
  have len : before.length = i.val*M.n+j.val := by
    dsimp only [before]
    rw [List.length_append,row_len,List.length_map]; simp [ids]
  refine ⟨after.flatMap encodeNat,?_⟩
  rw [field,bits,encodeNat,popBlock_block,all,List.flatMap_append,List.flatMap_cons,←len,skip]

def mult (B : ℕ) (z : Word) (i j : ℕ) := min
  (BinaryNat.fromBitsLE (payload (field z (i*graphOrder z+j)))) (2*B*(graphOrder z*graphOrder z))

theorem mult_fp (B : ℕ) {z : Word → Word} {i j : Word → ℕ} (hz : z ∈ FP) (hi : UnaryFn i) (hj : UnaryFn j) :
    UnaryFn fun t => mult B (z t) (i t) (j t) := by
  have n := graphOrder_fp.comp hz
  exact UnaryFn.fromBitsLE_min (mem_FP_comp (field_fp hz ((hi.mul n).add hj)) payload_fp) ((UnaryFn.const (2*B)).mul (n.mul n))

theorem mult_M (B : ℕ) (M : Multigraph) (bound : M.edgeCount ≤ (B : ℚ)*(M.n : ℚ)^2) (i j : Fin M.n) :
    mult B M.bits i j = M.multiplicity i j := by
  obtain ⟨t,h⟩ := field_value M i j
  rw [mult,order_M,h,encodeNat,payload_block,encodeNat_bits,BinaryNat.fromBitsLE_bits]
  apply min_eq_left
  have h₁ : (M.multiplicity i j : ℚ) ≤ ∑ v, (M.multiplicity i v : ℚ) :=
    Finset.single_le_sum (fun v _ => Nat.cast_nonneg _) (Finset.mem_univ j)
  have h₂ : (∑ v, (M.multiplicity i v : ℚ)) ≤ ∑ u, ∑ v, (M.multiplicity u v : ℚ) :=
    Finset.single_le_sum (fun u _ => Finset.sum_nonneg (fun w _ => Nat.cast_nonneg _)) (Finset.mem_univ i)
  unfold Multigraph.edgeCount at bound
  exact_mod_cast (show (M.multiplicity i j : ℚ) ≤ 2*(B : ℚ)*(M.n*M.n : ℚ) by nlinarith only [h₁,h₂,bound])

def rowPrefix (B : ℕ) (z : Word) (i k : ℕ) := ∑ j ∈ Finset.range k, mult B z i j

theorem rowPrefix_fp (B : ℕ) {z : Word → Word} {i k : Word → ℕ} (hz : z ∈ FP) (hi : UnaryFn i) (hk : UnaryFn k) :
    UnaryFn fun t => rowPrefix B (z t) (i t) (k t) :=
  sum_fp hk (mult_fp B (mem_FP_comp pairFst_mem_FP hz) hi.lift UnaryFn.index)

theorem rowPrefix_M (B : ℕ) (M : Multigraph) (bound : M.edgeCount ≤ (B : ℚ)*(M.n : ℚ)^2)
    (i : Fin M.n) (k : ℕ) (hk : k ≤ M.n) :
    rowPrefix B M.bits i k = ∑ j : Fin k, M.multiplicity i (Fin.castLE hk j) := by
  rw [rowPrefix,← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun j _ => mult_M B M bound i (Fin.castLE hk j))

def degree (B : ℕ) (z : Word) (i : ℕ) := rowPrefix B z i (graphOrder z)

theorem degree_fp (B : ℕ) {z : Word → Word} {i : Word → ℕ} (hz : z ∈ FP) (hi : UnaryFn i) :
    UnaryFn fun t => degree B (z t) (i t) := rowPrefix_fp B hz hi (graphOrder_fp.comp hz)

theorem degree_M (B : ℕ) (M : Multigraph) (bound : M.edgeCount ≤ (B : ℚ)*(M.n : ℚ)^2) (i : Fin M.n) :
    degree B M.bits i = incidence M i := by
  rw [degree,order_M,rowPrefix_M B M bound i _ le_rfl]; rfl

def needed (B : ℕ) (z : Word) := max (graphOrder z*graphOrder z) ((Finset.range (graphOrder z)).sup (degree B z))

theorem needed_fp (B : ℕ) : UnaryFn (needed B) :=
  (graphOrder_fp.mul graphOrder_fp).max (max_fp graphOrder_fp (degree_fp B pairFst_mem_FP UnaryFn.index))

theorem needed_M (B : ℕ) (M : Multigraph) (bound : M.edgeCount ≤ (B : ℚ)*(M.n : ℚ)^2) :
    needed B M.bits = request M := by
  rw [needed,order_M,request,pow_two]
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro a ha
    let i : Fin M.n := ⟨a,Finset.mem_range.mp ha⟩
    exact (degree_M B M bound i).le.trans (Finset.le_sup (Finset.mem_univ i))
  · apply Finset.sup_le
    intro i _
    exact (degree_M B M bound i).symm.le.trans (Finset.le_sup (Finset.mem_range.mpr i.isLt))

end
end Lax113256Proofs.IncidenceTable
