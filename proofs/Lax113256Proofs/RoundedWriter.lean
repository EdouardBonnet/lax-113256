import Lax113256.RoundedPower
import Lax113256Proofs.CapacityEncoding
import Lax113256Proofs.BinaryDivision
import Lax253009Proofs.RegisteredBridge.MultitapeTransducer
import Lax253009Proofs.RegisteredBridge.GraphAlgorithm

namespace Lax113256Proofs.RoundedWriter

open Lax641446.FiniteCuts Lax641446.GapReduction Lax113256.Hierarchies Lax113256.PowerCuts Lax113256.RoundedPower
open Lax113256Proofs.BitBlocks Lax113256Proofs.CapacityEncoding Lax113256Proofs.ThresholdArithmetic Lax113256Proofs.BinaryDivision
open Lax253009Proofs.PCPFoundation Lax253009Proofs.PCPFoundation.Complexity Lax253009Proofs.RegisteredBridge

private theorem fixed_power {f : Word → ℕ} (hf : UnaryFn f) (d : ℕ) : UnaryFn fun z => (f z)^d := by
  induction d with
  | zero => simpa using UnaryFn.const 1
  | succ d ih => simpa only [pow_succ] using ih.mul hf

private theorem rat_ceiling (a d : ℕ) (pd : 0 < d) :
    ⌈(a : ℚ) / d⌉₊ = a/d + if a%d = 0 then 0 else 1 := by
  have natEq : a = (a/d)*d+a%d := by simpa only [Nat.mul_comm d] using (Nat.div_add_mod a d).symm
  have eq : (a : ℚ) = ((a/d : ℕ) : ℚ)*d + (a%d : ℕ) := by exact_mod_cast natEq
  have pos : (0 : ℚ) < d := by exact_mod_cast pd
  by_cases zero : a%d = 0
  · have quotient : (a:ℚ)/d = (a/d : ℕ) := (div_eq_iff pos.ne').mpr (by simpa [zero] using eq)
    simp [zero,quotient]
  · rw [if_neg zero]
    apply (Nat.ceil_eq_iff (Nat.succ_ne_zero (a/d))).mpr
    have small : (a%d : ℕ) < d := Nat.mod_lt _ pd
    have gt : (0:ℚ) < (a%d : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero zero
    have lt : ((a%d : ℕ):ℚ) < d := by exact_mod_cast small
    simp only [Nat.succ_sub_one]
    push_cast
    exact ⟨(lt_div_iff₀ pos).mpr (by linarith),(div_le_iff₀ pos).mpr (by nlinarith)⟩

private def emit (d : ℕ) (z : Word) (u v : ℕ) :=
  let cell := atCell z (u*graphOrder z+v)
  block (ceilWord (digits ((graphOrder z)^(d+1)) 0 (numerator cell)) (denominator cell))

private theorem emit_fp (d : ℕ) {z : Word → Word} {i j : Word → ℕ}
    (hz : z ∈ FP) (hi : UnaryFn i) (hj : UnaryFn j) : (fun t => emit d (z t) (i t) (j t)) ∈ FP := by
  let n (t : Word) := graphOrder (z t)
  have hn : UnaryFn n := graphOrder_fp.comp hz
  let cell (t : Word) := atCell (z t) (i t*n t+j t)
  have hc : cell ∈ FP := atCell_fp hz ((hi.mul hn).add hj)
  have scaled := digits_fp (fixed_power hn (d+1)) (UnaryFn.const 0) (fun _ => Nat.zero_le _) (mem_FP_comp hc numerator_fp)
  have hden : (fun t => denominator (cell t)) ∈ FP := mem_FP_comp (f := cell) (g := denominator) hc denominator_fp
  exact output_block_fp (ceiling_fp (x := fun t => digits ((n t)^(d+1)) 0 (numerator (cell t)))
    (d := fun t => denominator (cell t)) scaled hden)

private theorem emit_spec (J : Graph) (d : ℕ) (u v : Fin J.n) : emit d (encodeGraph J) u v =
    encodeNat ⌈(J.n : ℚ)^(d+1)*J.capacity u v⌉₊ := by
  obtain ⟨tail,eq⟩ := reaches_cell J u v
  let q := J.capacity u v
  have nonneg : 0 ≤ q.num := Rat.num_nonneg.mpr (J.nonnegative u v)
  have rep : (q.num.natAbs : ℚ) / q.den = q := by
    have same : ((q.num.natAbs : ℕ):ℚ) = (q.num : ℚ) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) (Int.natAbs_of_nonneg nonneg)
    rw [same]
    exact Rat.num_div_den q
  have scale : ((J.n^(d+1)*q.num.natAbs : ℕ):ℚ)/q.den = (J.n : ℚ)^(d+1)*q := by
    push_cast
    rw [mul_div_assoc,rep]
  have pos : 0 < J.n^(d+1) := pow_pos (by have h := J.two_le; omega : 0 < J.n) _
  simp only [emit,graphOrder_bits,eq,numerator_rat,denominator_rat,encodeNat,encodeNat_bits]
  change block (ceilWord (digits (J.n^(d+1)) 0 q.num.natAbs.bits) q.den.bits) = _
  rw [digits_bits _ pos,Nat.add_zero,ceiling_spec _ _ q.den_pos,← rat_ceiling _ _ q.den_pos,scale]

/-- The first coordinate is the most significant. Only one differing coordinate can carry an edge. -/
private def selectEntry (n : ℕ) (entry : ℕ → ℕ → Word) : ℕ → ℕ → ℕ → Word
  | 0, _, _ => encodeNat 0
  | k+1, u, v =>
    let s := n^k
    if u/s = v/s then selectEntry n entry k (u%s) (v%s)
    else if u%s = v%s then entry (u/s) (v/s) else encodeNat 0

private theorem select_fp {n : Word → ℕ} {entry : Word → ℕ → ℕ → Word} (hn : UnaryFn n)
    (hE : ∀ (i j : Word → ℕ), UnaryFn i → UnaryFn j → (fun t => entry t (i t) (j t)) ∈ FP)
    (k : ℕ) {i j : Word → ℕ} (hi : UnaryFn i) (hj : UnaryFn j) :
    (fun t => selectEntry (n t) (entry t) k (i t) (j t)) ∈ FP := by
  induction k generalizing i j with
  | zero => exact constFn_mem_FP (encodeNat 0)
  | succ k ih =>
    have hs := fixed_power hn k
    exact (FPPred.eq (hi.div hs) (hj.div hs)).ite_mem_FP (ih (hi.mod hs) (hj.mod hs))
      ((FPPred.eq (hi.mod hs) (hj.mod hs)).ite_mem_FP (hE _ _ (hi.div hs) (hj.div hs)) (constFn_mem_FP _))

private theorem index_parts (n k : ℕ) (a : Fin n) (x : Tuple n k) :
    let v := ((tupleIndex n (k+1)) (a,x)).val
    v / n^k = a.val ∧ v % n^k = ((tupleIndex n k) x).val := by
  let u := (tupleIndex n k) x
  have pos : 0 < n^k := Nat.pos_of_ne_zero (fun h => by have := u.isLt; omega)
  change (u.val+n^k*a.val)/n^k = a.val ∧ (u.val+n^k*a.val)%n^k = u.val
  simp [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt u.isLt,Nat.mod_eq_of_lt u.isLt]

private theorem selected (J : Graph) (d k : ℕ) (x y : Tuple J.n k) :
    selectEntry J.n (emit d (encodeGraph J)) k ((tupleIndex J.n k x).val) ((tupleIndex J.n k y).val) =
      encodeNat ⌈(J.n : ℚ)^(d+1)*rawEdge J k x y⌉₊ := by
  induction k with
  | zero => simp [selectEntry,rawEdge]
  | succ k ih =>
    obtain ⟨a,x⟩ := x
    obtain ⟨b,y⟩ := y
    have hx := index_parts J.n k a x
    have hy := index_parts J.n k b y
    simp only [selectEntry,hx.1,hx.2,hy.1,hy.2]
    by_cases ab : a = b
    · subst b
      simp [J.diagonal,rawEdge,ih x y]
    · have neval : a.val ≠ b.val := fun h => ab (Fin.ext h)
      by_cases xy : x = y
      · subst y
        simp [ab,neval,rawEdge,emit_spec]
      · have ne : ((tupleIndex J.n k) x).val ≠ ((tupleIndex J.n k) y).val := fun h =>
          xy ((tupleIndex J.n k).injective (Fin.ext h))
        simp [ab,neval,rawEdge,xy,ne]

private def cellWord (d : ℕ) (z : Word) (i j : ℕ) :=
  selectEntry (graphOrder z) (emit d z) d i j

private def matrixWord (d : ℕ) (z : Word) := (List.range ((graphOrder z)^d)).flatMap fun i =>
  (List.range ((graphOrder z)^d)).flatMap fun j => cellWord d z i j

private def writeGraph (d : ℕ) (z : Word) := encodeNat ((graphOrder z)^d) ++ matrixWord d z

private theorem write_fp (d : ℕ) : writeGraph d ∈ FP := by
  let original (t : Word) := pairFst (pairFst t)
  have ho : original ∈ FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  let edge (t : Word) := cellWord d (original t) (pairSnd (pairFst t)).length (pairSnd t).length
  have he : edge ∈ FP := select_fp (graphOrder_fp.comp ho)
    (fun _ _ hi hj => emit_fp d ho hi hj) d (UnaryFn.length (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)) (UnaryFn.length pairSnd_mem_FP)
  let row (z : Word) := (List.range ((graphOrder (pairFst z))^d)).flatMap fun j => edge (pair z (List.replicate j true))
  have hr : row ∈ FP := by simpa only [row,List.length_replicate] using flatMap_range_mem_FP he ((fixed_power graphOrder_fp d).comp pairFst_mem_FP).mem_FP
  have matrix := flatMap_range_mem_FP hr (fixed_power graphOrder_fp d).mem_FP
  have hm : matrixWord d ∈ FP := mem_FP_of_eq matrix (by intro z; simp [matrixWord,row,edge,original])
  have hnum := output_block_fp (bits_mem_FP (fixed_power graphOrder_fp d))
  exact mem_FP_of_eq (Cobham.appendFn_mem_FP hnum hm) (by intro z; simp [writeGraph,encodeNat,encodeNat_bits])

private theorem write_spec (J : Graph) (d : ℕ) : writeGraph d (encodeGraph J) = (roundedGraph J d).bits := by
  simp only [writeGraph,matrixWord,Multigraph.bits,graphOrder_bits]
  apply congrArg (encodeNat (J.n^d) ++ ·)
  apply flatMap_range_finRange
  intro i hi
  apply flatMap_range_finRange
  intro j hj
  let u : Fin (J.n^d) := ⟨i,hi⟩
  let v : Fin (J.n^d) := ⟨j,hj⟩
  have h := selected J d d ((tupleIndex J.n d).symm u) ((tupleIndex J.n d).symm v)
  simpa only [cellWord,graphOrder_bits,Equiv.apply_symm_apply,u,v,roundedGraph] using h

/--
---
conclusion: Lax113256.RoundedPower.writer
---
Enumerate the tuples in base $n$. The quotient and remainder by each fixed coordinate stride
identify the only possible nonzero capacity. Read its binary rational from the input matrix,
multiply the numerator by the scale, and use binary long division to write the ceiling.
-/
theorem writer (d : ℕ) (_hd : 0 < d) :
    Polytime encodeGraph Multigraph.bits (fun J => roundedGraph J d) := by
  obtain ⟨M⟩ := FP_registered_computer (write_fp d)
  obtain ⟨N,_,finite⟩ := FiniteAlphabet.binary_computer M
  exact ⟨{ tm := N.tm
           inputAlphabet := N.inputAlphabet
           outputAlphabet := N.outputAlphabet
           time := N.time
           outputsFun J := by simpa only [id_eq,write_spec] using N.outputsFun (encodeGraph J) },finite⟩

end Lax113256Proofs.RoundedWriter
