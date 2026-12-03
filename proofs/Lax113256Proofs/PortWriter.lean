import Lax113256Proofs.NumberedPorts
import Lax113256Proofs.PortTable
import Lax920634.PolynomialConstruction
import Lax323828Proofs.PCPFoundation.Classes.PCP.Internal.UnaryList
import Lax323828Proofs.RegisteredBridge.GraphAlgorithm
import Lax323828Proofs.RegisteredBridge.MultitapeTransducer

namespace Lax113256Proofs.PortWriter

open Lax641446.GapReduction Lax113256.PortExpanders Lax113256Proofs.PortCycles Lax113256Proofs.NumberedPorts
open Lax113256Proofs.PortTable Lax113256Proofs.BitBlocks Lax113256Proofs.ThresholdArithmetic
open Lax920634.GraphEncoding Lax920634.ZigZagConstruction
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity Lax323828Proofs.RegisteredBridge

attribute [local irreducible] Lax920634.SeedSearch.seedDegree Lax920634.SeedSearch.poweringExponent
attribute [local irreducible] Lax920634.ZigZagConstruction.degree Lax920634.ZigZagConstruction.order selectedLevel

noncomputable section
open scoped Classical
private def lookup (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m+1, i => if i=m then f m else lookup f m i

private theorem lookup_eq (f : ℕ → ℕ) {i m : ℕ} (h : i < m) : lookup f m i = f i := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases eq : i = m
    · simp [lookup,eq]
    · rw [lookup,if_neg eq,ih (by omega)]

private theorem lookup_fp (f : ℕ → ℕ) (m : ℕ) {i : Word → ℕ} (hi : UnaryFn i) : UnaryFn fun z => lookup f m (i z) := by
  induction m with
  | zero => exact UnaryFn.const 0
  | succ m ih => exact UnaryFn.ite (FPPred.eq hi (UnaryFn.const m)) (UnaryFn.const (f m)) ih

private def labelVal (f : Fin 8 → ℕ) := lookup (fun i => f (Fin.ofNat 8 i)) 8

private theorem labelVal_eq (f : Fin 8 → ℕ) (i : Fin 8) : labelVal f i.val = f i := by
  rw [labelVal,lookup_eq _ i.isLt]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

private def move (z : Word) (a u : ℕ) :=
  let j := labelVal (fun p => (channel p).val) a
  if j = 0 then (u+1)%count z else if j = 1 then destination z u else u

private theorem move_fp {z : Word → Word} {a u : Word → ℕ} (hz : z ∈ FP) (ha : UnaryFn a) (hu : UnaryFn u) :
    UnaryFn fun t => move (z t) (a t) (u t) := by
  have hj : UnaryFn fun t => labelVal (fun p => (channel p).val) (a t) := lookup_fp _ _ ha
  exact UnaryFn.ite (FPPred.eq hj (UnaryFn.const 0)) ((hu.add (UnaryFn.const 1)).mod (count_fp.comp hz))
    (UnaryFn.ite (FPPred.eq hj (UnaryFn.const 1)) (destination_fp hz hu) hu)

private theorem step_val {n : ℕ} (μ : Equiv.Perm (Fin n)) (j : Fin 3) (u : Fin n) :
    (if j.val=0 then (u.val+1)%n else if j.val=1 then (μ u).val else u.val) =
      ((![finRotate n,μ,Equiv.refl _] j) u).val := by
  fin_cases j
  · exact (rotate_val u).symm
  · rfl
  · rfl

private theorem move_eq (z : Word) (s : Fin 8) (u : Fin (order (selectedLevel (z.length+2)))) :
    move z s.val u.val = ((steps _ (channel s)) u).val := by
  rw [move,labelVal_eq,count_eq,destination_eq,← matching_val]
  exact step_val _ _ _

private def relation (z : Word) (u v a b : ℕ) : Prop :=
  (u = v ∧ (b = (a+1)%8 ∨ a = (b+1)%8)) ∨
  (2 ≤ a ∧ b = labelVal (fun p => (mirror p).val) a ∧
    ((a%2 = 0 ∧ v = move z a u) ∨ (a%2 ≠ 0 ∧ u = move z a v)))

private theorem rel_fp {z : Word → Word} {u v a b : Word → ℕ} (hz : z ∈ FP) (hu : UnaryFn u)
    (hv : UnaryFn v) (ha : UnaryFn a) (hb : UnaryFn b) :
    FPPred fun t => relation (z t) (u t) (v t) (a t) (b t) := by
  have succ8 {x : Word → ℕ} (h : UnaryFn x) := (h.add (UnaryFn.const 1)).mod (UnaryFn.const 8)
  have cyc := (FPPred.eq hu hv).and ((FPPred.eq hb (succ8 ha)).or (FPPred.eq ha (succ8 hb)))
  have mir : UnaryFn fun t => labelVal (fun p => (mirror p).val) (a t) := lookup_fp _ _ ha
  have even := FPPred.eq (ha.mod (UnaryFn.const 2)) (UnaryFn.const 0)
  exact cyc.or ((FPPred.le (UnaryFn.const 2) ha).and ((FPPred.eq hb mir).and
    ((even.and (FPPred.eq hv (move_fp hz ha hu))).or (even.not.and (FPPred.eq hu (move_fp hz ha hv))))))

private theorem semantic {n : ℕ} (P : Fin 3 → Equiv.Perm (Fin n)) (u v : Fin n) (a b : Fin 8) :
    ((u.val = v.val ∧ (b.val = (a.val+1)%8 ∨ a.val = (b.val+1)%8)) ∨
      (2 ≤ a.val ∧ b.val = (mirror a).val ∧
       ((a.val%2 = 0 ∧ v.val = (P (channel a) u).val) ∨
        (a.val%2 ≠ 0 ∧ u.val = (P (channel a) v).val)))) ↔ (network P).Adj (u,a) (v,b) := by
  have plus : ∀ a b : Fin 8, b.val = (a.val+1)%8 ↔ b = a+1 := by decide
  have minus : ∀ a b : Fin 8, a = b+1 ↔ b = a-1 := by decide
  simp only [plus a b,plus b a,minus a b,Fin.val_inj]
  change (u = v ∧ (b = a+1 ∨ b = a-1)) ∨ (2 ≤ a.val ∧ b = mirror a ∧ _) ↔
    (v,b) = (u,a+1) ∨ (v,b) = (u,a-1) ∨ (¬reserved a ∧ (v,b) = mate P (u,a))
  by_cases r : reserved a
  · have no : ¬2 ≤ a.val := by change a.val < 2 at r; omega
    simp [r,no,Prod.mk.injEq,(show u = v ↔ v = u from eq_comm),and_or_left]
  · have active : 2 ≤ a.val := by change ¬a.val < 2 at r; omega
    by_cases l : left a
    · change a.val%2=0 at l
      simp [active,r,mate,left,l,Prod.mk.injEq,(show u = v ↔ v = u from eq_comm)]; tauto
    · change a.val%2≠0 at l
      simp [active,r,mate,left,l,Prod.mk.injEq,(show u = v ↔ v = u from eq_comm),Equiv.eq_symm_apply]; tauto

private theorem rel_spec (z : Word) (u v : Fin (order (selectedLevel (z.length+2)))) (a b : Fin 8) :
    relation z u v a b ↔ (network (steps (selectedLevel (z.length+2)))).Adj (u,a) (v,b) := by
  simpa only [relation,labelVal_eq,move_eq] using semantic (steps _) u v a b

private def output (z : Word) := encodeNat (count z*8) ++ (List.range (count z*8)).flatMap fun u =>
  (List.range (count z*8)).map fun v => decide (relation z (u/8) (v/8) (u%8) (v%8))

private theorem output_fp : output ∈ FP := by
  let n (z : Word) := count z*8
  have hn : UnaryFn n := count_fp.mul (UnaryFn.const 8)
  let src (t : Word) := pairFst (pairFst t)
  let i (t : Word) := (pairSnd (pairFst t)).length
  let j (t : Word) := (pairSnd t).length
  have hz : src ∈ FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have hi : UnaryFn i := UnaryFn.length (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
  have hj : UnaryFn j := UnaryFn.length pairSnd_mem_FP
  let p (t : Word) := relation (src t) ((i t)/8) ((j t)/8) ((i t)%8) ((j t)%8)
  have h : FPPred p := rel_fp hz (hi.div (UnaryFn.const 8)) (hj.div (UnaryFn.const 8))
    (hi.mod (UnaryFn.const 8)) (hj.mod (UnaryFn.const 8))
  let row (t : Word) := (List.range (n (pairFst t))).map fun v =>
    decide (relation (pairFst t) ((pairSnd t).length/8) (v/8) ((pairSnd t).length%8) (v%8))
  have hr : row ∈ FP := bitwise_mem_FP (hn.comp pairFst_mem_FP).mem_FP h.flag_mem_FP (by intro x t; simp [p,src,i,j])
  have matrix := flatMap_range_mem_FP hr hn.mem_FP
  have head := output_block_fp (bits_mem_FP hn)
  apply mem_FP_of_eq (Cobham.appendFn_mem_FP head matrix)
  intro z
  simp [output,row,n,encodeNat,encodeNat_bits]

private theorem matrix_agrees {n : ℕ} (G : SimpleGraph (Fin n × Fin 8)) (R : ℕ → ℕ → ℕ → ℕ → Prop)
    (h : ∀ (u v : Fin n) (a b : Fin 8), R u v a b ↔ G.Adj (u,a) (v,b)) :
    ((List.range (n*8)).flatMap fun i => (List.range (n*8)).map fun j =>
      decide (R (i/8) (j/8) (i%8) (j%8))) = (List.finRange (n*8)).flatMap fun i =>
      (List.finRange (n*8)).map fun j => decide (G.Adj (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)) := by
  apply flatMap_range_finRange
  intro i hi
  rw [List.map_eq_flatMap,List.map_eq_flatMap]
  apply flatMap_range_finRange
  intro j hj
  let u := (finProdFinEquiv (m := n) (n := 8)).symm ⟨i,hi⟩
  let v := (finProdFinEquiv (m := n) (n := 8)).symm ⟨j,hj⟩
  change [decide (R u.1.val v.1.val u.2.val v.2.val)] = [decide (G.Adj u v)]
  rw [h u.1 v.1 u.2 v.2]

private theorem output_eq (z : Word) : output z = (gadget z.length).bits := by
  rw [output,count_eq]
  exact congrArg (_ ++ ·) (matrix_agrees _ (relation z) (rel_spec z))

attribute [local irreducible] gadget output sizeConstant inverseExpansion

private theorem realize {α β : Type} (ea : α → Word) (eb : β → Word) (f : α → β)
    (g : Word → Word) (run : g ∈ FP) (spec : ∀ a, g (ea a) = eb (f a)) : Polytime ea eb f := by
  obtain ⟨M⟩ := FP_registered_computer run
  obtain ⟨N,_,finite⟩ := FiniteAlphabet.binary_computer M
  refine ⟨{ tm := N.tm
            inputAlphabet := N.inputAlphabet
            outputAlphabet := N.outputAlphabet
            time := N.time
            outputsFun := ?_ },finite⟩
  intro a
  rw [← spec a]
  exact N.outputsFun (ea a)

theorem writer : Polytime (fun b => List.replicate b true) Gadget.bits gadget := by
  apply realize _ _ _ output output_fp
  intro b
  exact (output_eq _).trans (congrArg (fun n => (gadget n).bits) (List.length_replicate (a := true) (n := b)))

/--
---
conclusion: Lax113256.PortExpanders.family
---
Use the registered zig-zag expander and replace each numbered vertex by an 8-cycle.
Three disjoint matchings join opposite parities according to a cyclic shift, the
expander's port involution, and the identity. The 2 remaining positions are adjacent
degree-2 ports. The path and matching edges of the original expander lift to this graph.
-/
theorem family : ∃ c A : ℕ, 0 < c ∧ 0 < A ∧ Family c A :=
  ⟨sizeConstant,inverseExpansion,constants_pos.1,constants_pos.2,gadget,writer,port_spec⟩

end
end Lax113256Proofs.PortWriter
