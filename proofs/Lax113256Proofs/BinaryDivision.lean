import Lax113256Proofs.ThresholdArithmetic
import Lax323828Proofs.PCPFoundation.Classes.Containments.Internal.BinArith
import Lax323828Proofs.PCPFoundation.Classes.PCP.Internal.StripTrailing
import Lax323828Proofs.RegisteredBridge.TM2InputOutput

namespace Lax113256Proofs.BinaryDivision

open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
open Lax323828Proofs.RegisteredBridge Lax113256Proofs.ThresholdArithmetic

private def flip (x : Word) := x.map Bool.not

private theorem flip_val (x : Word) :
    binValLE (flip x) + binValLE x + 1 = 2^x.length := by
  induction x with
  | nil => rfl
  | cons b t ih =>
    change binValLE ((!b) :: flip t) + binValLE (b :: t) + 1 = 2^(t.length+1)
    rw [binValLE_cons,binValLE_cons,pow_succ]
    cases b <;> simp <;> omega

private theorem flip_fp {f : Word → Word} (hf : f ∈ FP) : (fun z => flip (f z)) ∈ FP := by
  apply mem_FP_of_eq (mem_FP_comp hf (FiniteEncoding.flatMap_mem_FP (fun b => [!b])))
  intro z
  exact List.map_eq_flatMap.symm

private def pad (x : Word) (n : ℕ) := x ++ List.replicate n false

private theorem pad_val (x : Word) (n : ℕ) : binValLE (pad x n) = binValLE x := by
  induction x with
  | nil => exact binValLE_replicate_false n
  | cons b t ih => change binValLE (b :: pad t n) = binValLE (b :: t); rw [binValLE_cons,binValLE_cons,ih]

private theorem pad_fp {f : Word → Word} {n : Word → ℕ} (hf : f ∈ FP) (hn : UnaryFn n) :
    (fun z => pad (f z) (n z)) ∈ FP := Cobham.appendFn_mem_FP hf (hn.replicate_mem_FP false)

private def diff (a d : Word) := flip (addBits (flip a) d)

private theorem diff_length (a d : Word) (h : d.length = a.length) : (diff a d).length = a.length := by
  simp [diff,flip,h]

private theorem diff_val (a d : Word) (h : d.length = a.length) (le : binValLE d ≤ binValLE a) :
    binValLE (diff a d) + binValLE d = binValLE a := by
  have fl : (flip a).length = a.length := by simp [flip]
  have f := flip_val a
  have fit : binValLE (flip a) + binValLE d < 2^(flip a).length := by rw [fl]; omega
  have sc := binValLE_addBits (flip a) d (h.trans fl.symm) fit
  have fc := flip_val (addBits (flip a) d)
  rw [addBits_length _ _ (h.trans fl.symm),fl] at fc
  unfold diff
  omega

private theorem diff_fp {a d : Word → Word} (ha : a ∈ FP) (hd : d ∈ FP) :
    (fun z => diff (a z) (d z)) ∈ FP := flip_fp (addBitsFn_mem_FP (flip_fp ha) hd)

/-- One long-division step on little-endian quotient and remainder words. -/
private def advance (b : Bool) (d q r : Word) : Word × Word :=
  let u := pad (b :: r) d.length
  let v := pad d (r.length+1)
  if binValLE u < binValLE v then (false :: q,u) else (true :: q,diff u v)

private theorem advance_fp (b : Bool) {d q r : Word → Word} (hd : d ∈ FP) (hq : q ∈ FP) (hr : r ∈ FP) :
    (fun z => let w := advance b (d z) (q z) (r z); pair w.1 w.2) ∈ FP := by
  let u (z : Word) := pad (b :: r z) (d z).length
  let v (z : Word) := pad (d z) ((r z).length+1)
  have hu : u ∈ FP := pad_fp (mem_FP_comp hr (Cobham.cons_mem_FP b)) (UnaryFn.length hd)
  have hv : v ∈ FP := pad_fp hd ((UnaryFn.length hr).add (UnaryFn.const 1))
  have flags := ltFlagFn_mem_FP hu hv
  have hl : FPPred (fun z => binValLE (u z) < binValLE (v z)) := (head_true_fp flags).of_iff fun z => by
    have dims : (v z).length = (u z).length := by simp [u,v,pad]; omega
    rw [← ltFlag_eq_true_iff _ _ dims]
    rcases ltFlag_flag (u z) (v z) dims with h|h <;> simp [h]
  have yes := mem_FP_pair (mem_FP_comp hq (Cobham.cons_mem_FP false)) hu
  have no := mem_FP_pair (mem_FP_comp hq (Cobham.cons_mem_FP true)) (diff_fp hu hv)
  apply mem_FP_of_eq (hl.ite_mem_FP yes no)
  intro z
  unfold advance
  by_cases h : binValLE (u z) < binValLE (v z) <;> simp only [u,v] at h ⊢ <;> simp [h]

private def divide (d : Word) : Word → Word × Word
  | [] => ([],[])
  | b :: t => let w := divide d t; advance b d w.1 w.2

private theorem sizes (d x : Word) :
    (divide d x).1.length = x.length ∧ (divide d x).2.length = x.length*(d.length+1) := by
  induction x with
  | nil => simp [divide]
  | cons b t ih =>
    have l : (pad d ((divide d t).2.length+1)).length =
        (pad (b :: (divide d t).2) d.length).length := by simp [pad]; omega
    simp only [divide,advance]
    split
    · simp [pad,ih,Nat.succ_mul]; omega
    · simp only [List.length_cons,diff_length _ _ l]
      simp [pad,ih,Nat.succ_mul]; omega

private theorem correct (d x : Word) (pos : 0 < binValLE d) :
    binValLE x = binValLE (divide d x).1 * binValLE d + binValLE (divide d x).2 ∧
    binValLE (divide d x).2 < binValLE d := by
  induction x with
  | nil => exact ⟨by simp [divide,binValLE],pos⟩
  | cons b t ih =>
    let q := (divide d t).1
    let r := (divide d t).2
    change binValLE t = binValLE q * binValLE d + binValLE r ∧ binValLE r < _ at ih
    let u := pad (b :: r) d.length
    let v := pad d (r.length+1)
    have ru : binValLE u = b.toNat + 2*binValLE r := by simp only [u,pad_val,binValLE_cons]
    have dv : binValLE v = binValLE d := pad_val _ _
    have l : v.length = u.length := by simp [u,v,pad]; omega
    have bit : b.toNat ≤ 1 := by cases b <;> decide
    obtain ⟨prev,small⟩ := ih
    change binValLE (b::t) = binValLE (advance b d q r).1 * binValLE d + binValLE (advance b d q r).2 ∧ _
    rw [binValLE_cons]
    change _ ∧ binValLE (advance b d q r).2 < binValLE d
    unfold advance
    by_cases h : binValLE u < binValLE v
    · rw [if_pos h]
      simp only [binValLE_cons,Bool.toNat_false,Nat.zero_add]
      refine ⟨?_,?_⟩
      · change _ = _ + binValLE u; nlinarith [prev,ru]
      · change binValLE u < _; omega
    · rw [if_neg h]
      have diff := diff_val u v l (by omega)
      simp only [binValLE_cons,Bool.toNat_true]
      refine ⟨?_,?_⟩
      · change _ = _ + binValLE (BinaryDivision.diff u v); nlinarith [prev,diff,ru,dv]
      · change binValLE (BinaryDivision.diff u v) < _; omega

private theorem divide_fp : (fun z : Word =>
    let w := divide (pairFst z) (pairSnd z); pair w.1 w.2) ∈ FP := by
  let den (z : Word) := pairFst (pairFst z)
  let state (z : Word) := pairSnd (pairFst z)
  have hd : den ∈ FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have hs : state ∈ FP := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  let emit (b : Bool) (z : Word) := let w := advance b (den z) (pairFst (state z)) (pairSnd (state z)); pair w.1 w.2
  have he (b : Bool) : emit b ∈ FP := advance_fp b hd (mem_FP_comp hs pairFst_mem_FP) (mem_FP_comp hs pairSnd_mem_FP)
  let folded (z t : Word) := let w := divide (pairFst z) t; pair w.1 w.2
  apply recFold_mem_FP_of_bound (g := folded) (he false) (he true) (constFn_mem_FP (pair [] [])) pairFst_mem_FP pairSnd_mem_FP
  · intro z; rfl
  · intro z t; simp [folded,emit,den,state,divide]
  · intro z t; simp [folded,emit,den,state,divide]
  · exact ((PolyBound.id.mul (PolyBound.id.add (PolyBound.const 3))).add (PolyBound.const 2))
  · intro z t ht
    have le := ht.length_le.trans (pairSnd_length_le z)
    have de := pairFst_length_le z
    simp only [folded,pair_length,(sizes _ _).1,(sizes _ _).2]
    nlinarith [Nat.mul_le_mul le (Nat.add_le_add_right de 1)]

private theorem minimal_fp {f : Word → Word} (hf : f ∈ FP) :
    (fun z => (binValLE (f z)).bits) ∈ FP := by
  apply mem_FP_of_eq (mem_FP_comp (mem_FP_pair (constFn_mem_FP []) hf) stripFn_mem_FP)
  intro z; simp [stripFn_eq,stripTrailing_eq_bits]

/-- Binary ceiling division; the numerator and denominator may have arbitrary bit length. -/
def ceilWord (x d : Word) : Word :=
  let w := divide d x
  let q := (binValLE w.1).bits
  if (binValLE w.2).bits = [] then q else digits 1 1 q

theorem ceiling_fp {x d : Word → Word} (hx : x ∈ FP) (hd : d ∈ FP) :
    (fun z => ceilWord (x z) (d z)) ∈ FP := by
  have run := mem_FP_comp (mem_FP_pair hd hx) divide_fp
  let w (z : Word) := divide (d z) (x z)
  have run' : (fun z => pair (w z).1 (w z).2) ∈ FP := mem_FP_of_eq run (by intro z; simp [w])
  have q : (fun z => (binValLE (w z).1).bits) ∈ FP := minimal_fp
    (mem_FP_of_eq (mem_FP_comp run' pairFst_mem_FP) (by intro z; simp))
  have r : (fun z => (binValLE (w z).2).bits) ∈ FP := minimal_fp
    (mem_FP_of_eq (mem_FP_comp run' pairSnd_mem_FP) (by intro z; simp))
  have empty := (FPPred.eq (UnaryFn.length r) (UnaryFn.const 0)).of_iff
    (q := fun z => (binValLE (w z).2).bits = []) (by intro z; simp)
  exact empty.ite_mem_FP q (product_fp (UnaryFn.const 1) q)

theorem ceiling_spec (a d : ℕ) (pos : 0 < d) :
    ceilWord a.bits d.bits = (a / d + if a%d = 0 then 0 else 1).bits := by
  obtain ⟨h,small⟩ := correct d.bits a.bits (by simpa [binValLE_bits])
  simp only [binValLE_bits] at h small
  let w := divide d.bits a.bits
  change a = binValLE w.1*d + binValLE w.2 at h
  change binValLE w.2 < d at small
  have quo : a / d = binValLE w.1 := by
    rw [h,Nat.mul_comm (binValLE w.1) d,Nat.mul_add_div pos,Nat.div_eq_of_lt small,Nat.add_zero]
  have rem : a % d = binValLE w.2 := by rw [h,Nat.mul_comm (binValLE w.1) d,Nat.mul_add_mod,Nat.mod_eq_of_lt small]
  change (if (binValLE w.2).bits = [] then _ else _) = _
  rw [← quo,← rem]
  by_cases zero : a%d = 0
  · simp [zero]
  · have nz : (a%d).bits ≠ [] := fun he => zero (by simpa [he,binValLE] using (binValLE_bits (a%d)).symm)
    simp [zero,nz,digits_bits (a := 1) (by decide)]

end Lax113256Proofs.BinaryDivision
