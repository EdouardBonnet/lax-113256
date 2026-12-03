import Lax323828Proofs.PCPFoundation.Classes.P.NatCodes
import Lax323828Proofs.RegisteredBridge.ComputableFiniteFunctions
import Mathlib.Computability.Encoding
import Mathlib.Tactic

namespace Lax113256Proofs.ThresholdArithmetic

open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
open Lax323828Proofs.RegisteredBridge

abbrev Word := List Bool

theorem encodeNat_bits (n : ℕ) : Computability.encodeNat n = n.bits := by
  have pos (p : PosNum) : Computability.encodePosNum p = (p : ℕ).bits := by
    induction p with
    | one => rfl
    | bit0 p ih => simpa [Computability.encodePosNum,PosNum.cast_bit0,← two_mul,Nat.bit0_bits _ (PosNum.cast_pos p).ne'] using congrArg (false :: ·) ih
    | bit1 p ih => simpa [Computability.encodePosNum,PosNum.cast_bit1,← two_mul,Nat.bit1_bits] using congrArg (true :: ·) ih
  have num (p : Num) : Computability.encodeNum p = (p : ℕ).bits := by
    cases p with
    | zero => rfl
    | pos p => exact pos p
  simpa [Computability.encodeNat,Num.to_of_nat] using num (n : Num)

private def column (a c : ℕ) (b : Bool) := c + if b then a else 0

/-- Read low bits first. The remaining carry is written in minimal binary. -/
def digits (a c : ℕ) : Word → Word
  | [] => c.bits
  | b :: t => let v := column a c b
              decide (v % 2 = 1) :: digits a (v / 2) t

theorem digits_bits (a : ℕ) (ha : 0 < a) (k c : ℕ) :
    digits a c k.bits = (a*k+c).bits := by
  induction k using Nat.binaryRec' generalizing c with
  | zero => simp [digits]
  | bit b k hk ih =>
    rw [Nat.bits_append_bit _ _ hk,digits,ih]
    let v := column a c b
    have bv : (decide (v % 2 = 1)).toNat = v % 2 := by
      have := Nat.mod_lt v (by decide : 0 < 2)
      by_cases h : v%2 = 1 <;> simp [h]
      omega
    have decomp : a * Nat.bit b k + c = Nat.bit (decide (v%2 = 1)) (a*k + v/2) := by
      simp only [Nat.bit_val,bv,Nat.mul_add]
      have h : a * b.toNat + c = v := by cases b <;> simp [v,column,Nat.add_comm]
      have mod := Nat.mod_add_div v 2
      nlinarith only [h,mod]
    rw [decomp,Nat.bits_append_bit]
    intro hz
    have hpos : 0 < a * Nat.bit b k + c := by
      have kp : 0 < Nat.bit b k := by
        by_cases h : k = 0
        · simp [h,hk h,Nat.bit_val]
        · rw [Nat.bit_val]
          omega
      exact Nat.add_pos_left (Nat.mul_pos ha kp) _
    rw [decomp,hz,Nat.bit_val] at hpos
    cases h : decide (v % 2 = 1)
    · rw [h] at hpos
      simp at hpos
    · rfl

structure State where
  factor : ℕ
  carry : ℕ
  unread : Word
  reversed : Word

private def pack (s : State) : Word :=
  pair (pair (List.replicate s.factor true) (List.replicate s.carry true)) (pair s.unread s.reversed)

private def next (s : State) : State :=
  let v := column s.factor s.carry (s.unread.headD false)
  ⟨s.factor,v/2,s.unread.tail,decide (v%2 = 1) :: s.reversed⟩

private def result (s : State) := s.reversed.reverse ++ digits s.factor s.carry s.unread

private theorem next_result (s : State) (h : s.unread ≠ []) : result (next s) = result s := by
  obtain ⟨a,c,x,out⟩ := s
  cases x with
  | nil => exact (h rfl).elim
  | cons b t => simp [result,next,digits,List.append_assoc]

private theorem run_bounds (s : State) (hc : s.carry ≤ s.factor) (j : ℕ) (hj : j ≤ s.unread.length) :
    let u := next^[j] s
    u.factor = s.factor ∧ u.carry ≤ s.factor ∧ u.unread.length = s.unread.length-j ∧
      u.reversed.length = s.reversed.length+j ∧ result u = result s := by
  induction j with
  | zero => exact ⟨rfl,hc,by simp,by simp,rfl⟩
  | succ j ih =>
    obtain ⟨a,c,n,o,v⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    let u := next^[j] s
    have hn : u.unread ≠ [] := by
      intro h
      change u.unread.length = _ at n
      rw [h] at n
      simp at n
      omega
    have small : column u.factor u.carry (u.unread.headD false) ≤ 2*s.factor := by
      unfold column
      change u.factor = _ at a
      change u.carry ≤ _ at c
      split <;> omega
    exact ⟨a,Nat.div_le_of_le_mul small,by simp [next,List.length_tail,n]; omega,
      by simp [next,o,Nat.add_assoc],(next_result u hn).trans v⟩

theorem take_fp {n : Word → ℕ} {f : Word → Word} (hn : UnaryFn n) (hf : f ∈ FP) :
    (fun z => (f z).take (n z)) ∈ FP := by
  simpa only [List.length_replicate] using Cobham.takeLenFn_mem_FP hn.mem_FP hf

theorem drop_fp {n : Word → ℕ} {f : Word → Word} (hn : UnaryFn n) (hf : f ∈ FP) :
    (fun z => (f z).drop (n z)) ∈ FP := by
  apply CobhamFP_subset_FP
  change Cobham (fun v : Fin 1 → Word => (f (v 0)).drop (n (v 0)))
  simpa only [List.length_replicate] using Cobham.dropFn (FP_subset_CobhamFP hn.mem_FP) (FP_subset_CobhamFP hf)

theorem head_true_fp {f : Word → Word} (hf : f ∈ FP) : FPPred (fun z => (f z).headD false = true) := by
  have h := FPPred.of_bounded_key (FiniteEncoding.take_mem_FP hf 1)
    (fun z => List.length_take_le 1 (f z)) (fun k => k.headD false = true)
  exact h.of_iff fun z => by cases f z <;> simp

private def factorWord (z : Word) := pairFst (pairFst z)
private def carryWord (z : Word) := pairSnd (pairFst z)
private def unreadWord (z : Word) := pairFst (pairSnd z)
private def outputWord (z : Word) := pairSnd (pairSnd z)
private def value (z : Word) := column (factorWord z).length (carryWord z).length ((unreadWord z).headD false)

private def step (z : Word) : Word :=
  pair (pair (factorWord z) (List.replicate (value z / 2) true))
    (pair ((unreadWord z).tail) (decide (value z % 2 = 1) :: outputWord z))

private theorem step_pack (s : State) : step (pack s) = pack (next s) := by
  simp [step,pack,next,value,factorWord,carryWord,unreadWord,outputWord]

private theorem step_fp : step ∈ FP := by
  have a : factorWord ∈ FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have c : carryWord ∈ FP := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have x : unreadWord ∈ FP := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have r : outputWord ∈ FP := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  have v : UnaryFn value := (UnaryFn.length c).add (UnaryFn.ite (head_true_fp x) (UnaryFn.length a) (UnaryFn.const 0))
  have flag := (FPPred.eq (v.mod (UnaryFn.const 2)) (UnaryFn.const 1)).flag_mem_FP
  have tail : (fun z => (unreadWord z).tail) ∈ FP :=
    mem_FP_of_eq (FiniteEncoding.drop_mem_FP x 1) (fun z => by cases unreadWord z <;> rfl)
  exact mem_FP_pair (mem_FP_pair a ((v.div (UnaryFn.const 2)).mem_FP))
    (mem_FP_pair tail (Cobham.appendFn_mem_FP flag r))

/-- Multiplication by a unary coefficient, with a bounded initial carry. -/
theorem digits_fp {a c : Word → ℕ} {x : Word → Word} (ha : UnaryFn a) (hc : UnaryFn c)
    (boundCarry : ∀ z, c z ≤ a z) (hx : x ∈ FP) :
    (fun z => digits (a z) (c z) (x z)) ∈ FP := by
  let start (z : Word) : State := ⟨a z,c z,x z,[]⟩
  let init (z : Word) := pack (start z)
  have hinit : init ∈ FP := mem_FP_pair (mem_FP_pair ha.mem_FP hc.mem_FP)
    (mem_FP_pair hx (constFn_mem_FP []))
  have bound : UnaryFn (fun z => 10*(a z+(x z).length+1)) :=
    (UnaryFn.const 10).mul ((ha.add (UnaryFn.length hx)).add (UnaryFn.const 1))
  have semi : Function.Semiconj pack next step := fun s => (step_pack s).symm
  have loop := iterate_mem_FP (F := step) (init := init) (ruler := x)
    step_fp hinit hx bound.mem_FP (fun z j hj => by
      change (step^[j] (pack (start z))).length ≤ _
      rw [← semi.iterate_right j (start z),List.length_replicate]
      obtain ⟨af,cf,nf,of',_⟩ := run_bounds (start z) (boundCarry z) j hj
      simp only [pack,pair_length,List.length_replicate]
      dsimp only [start,List.length_nil] at af cf nf of' ⊢
      omega)
  have tailBits : (fun z => (carryWord z).length.bits) ∈ FP :=
    bits_mem_FP (UnaryFn.length (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP))
  have finish := Cobham.appendFn_mem_FP
    (mem_FP_comp (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP) reverse_mem_FP) tailBits
  apply mem_FP_of_eq (mem_FP_comp loop finish)
  intro z
  change (outputWord (step^[((x z).length)] (pack (start z)))).reverse ++
    (carryWord (step^[((x z).length)] (pack (start z)))).length.bits = _
  rw [← semi.iterate_right _ (start z)]
  let u := next^[((x z).length)] (start z)
  obtain ⟨_,_,count,_,same⟩ := run_bounds (start z) (boundCarry z) (x z).length (le_refl _)
  have empty : u.unread = [] := List.length_eq_zero_iff.mp (by simpa [u,start] using count)
  change result u = digits (a z) (c z) (x z) at same
  change (outputWord (pack u)).reverse ++ (carryWord (pack u)).length.bits = _
  simpa only [result,empty,digits,outputWord,carryWord,pack,pairSnd_pair,pairFst_pair,List.length_replicate] using same

/-- Multiply the successor of a binary input by the coefficient. -/
theorem product_fp {a : Word → ℕ} {x : Word → Word} (ha : UnaryFn a) (hx : x ∈ FP) :
    (fun z => digits (a z) (a z) (x z)) ∈ FP := digits_fp ha ha (fun _ => le_rfl) hx

end Lax113256Proofs.ThresholdArithmetic
