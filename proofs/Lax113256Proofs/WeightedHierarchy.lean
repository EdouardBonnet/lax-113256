import Lax113256.Hierarchies
import Mathlib.Tactic

namespace Lax113256Proofs.WeightedHierarchy

open Lax183560 Lax113256.Hierarchies

noncomputable section
open scoped Classical
variable {V : Type} [DecidableEq V]

def rectangle (w : V → V → ℚ) (a b : Finset V) : ℚ := ∑ x ∈ a, ∑ y ∈ b, w x y

def internal (w : V → V → ℚ) (a : Finset V) : ℚ := rectangle w a a / 2

def branchLoad (w : V → V → ℚ) : BranchDecompositions.BinaryTree V → ℚ
  | .leaf _ => 0
  | .fork l r => rectangle w l.leaves.toFinset r.leaves.toFinset + max (branchLoad w l) (branchLoad w r)

omit [DecidableEq V] in
theorem rectangle_nonneg {w : V → V → ℚ} (hw : ∀ x y, 0 ≤ w x y) (a b : Finset V) :
    0 ≤ rectangle w a b :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hw x y

theorem fork_valid {l r : BranchDecompositions.BinaryTree V} {A B : Finset V}
    (hl : l.Valid A) (hr : r.Valid B) (dj : Disjoint A B) :
    (l.fork r).Valid (A ∪ B) := by
  refine ⟨hl.1.append hr.1 ?_,?_⟩
  · intro x hx hx'
    exact Finset.disjoint_left.mp dj (hl.2 ▸ List.mem_toFinset.mpr hx) (hr.2 ▸ List.mem_toFinset.mpr hx')
  · simp only [BranchDecompositions.BinaryTree.leaves,List.toFinset_append,hl.2,hr.2]

theorem terminal_tree (w : V → V → ℚ) (hw : ∀ x y, 0 ≤ w x y) (sym : ∀ x y, w x y = w y x)
    (A : Finset V) (ha : A.Nonempty) : ∃ t : BranchDecompositions.BinaryTree V, t.Valid A ∧ branchLoad w t ≤ internal w A := by
  induction A using Finset.induction_on with
  | empty => simp at ha
  | @insert x a hx ih =>
    by_cases ne : a.Nonempty
    · obtain ⟨t,valid,budget⟩ := ih ne
      let v : BranchDecompositions.BinaryTree V := .leaf x
      have singleton : v.Valid {x} := by simp [v,BranchDecompositions.BinaryTree.Valid,BranchDecompositions.BinaryTree.leaves]
      have dj : Disjoint {x} a := Finset.disjoint_singleton_left.mpr hx
      have vld := fork_valid singleton valid dj
      refine ⟨v.fork t,by simpa using vld,?_⟩
      have flip : (∑ y ∈ a, w y x) = ∑ y ∈ a, w x y :=
        Finset.sum_congr rfl (fun y _ => sym y x)
      have old : 0 ≤ rectangle w a a := rectangle_nonneg hw _ _
      have root : rectangle w {x} a = ∑ y ∈ a, w x y := by simp [rectangle]
      simp only [branchLoad,singleton.2,valid.2,root]
      change _ + max 0 (branchLoad w t) ≤ _
      have add : internal w (insert x a) = w x x/2 + (∑ y ∈ a, w x y) + internal w a := by
        simp only [internal,rectangle, Finset.sum_insert hx,Finset.sum_add_distrib,flip]
        ring
      rw [add]
      unfold internal at budget ⊢
      have m : max 0 (branchLoad w t) ≤ rectangle w a a / 2 := max_le (by linarith) budget
      linarith [hw x x]
    · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
      subst a
      exact ⟨.leaf x,by simp [BranchDecompositions.BinaryTree.Valid,BranchDecompositions.BinaryTree.leaves],by simpa [branchLoad,internal,rectangle] using div_nonneg (hw x x) (by norm_num : (0:ℚ) ≤ 2)⟩

theorem rounding_load {n : ℕ} (w : Fin n → Fin n → ℚ) (m : Weight n) (c : ℚ) (hc : 0 ≤ c)
    (h : ∀ x y, (m x y : ℚ) ≤ c * w x y + 1)
    (t : BranchDecompositions.BinaryTree (Fin n)) (valid : t.leaves.Nodup) :
    (load m t : ℚ) ≤ c * branchLoad w t + (t.leaves.length : ℚ)^2 := by
  induction t with
  | leaf v => simp [load,branchLoad,BranchDecompositions.BinaryTree.leaves]
  | fork l r il ir =>
    obtain ⟨hl,hr,_⟩ := List.nodup_append.mp valid
    let A := l.leaves.toFinset
    let B := r.leaves.toFinset
    have left : (A.card : ℚ) = l.leaves.length := by exact_mod_cast List.toFinset_card_of_nodup hl
    have right : (B.card : ℚ) = r.leaves.length := by exact_mod_cast List.toFinset_card_of_nodup hr
    have cross : (between m A B : ℚ) ≤ c * rectangle w A B + l.leaves.length*r.leaves.length := by
      have estimate := Finset.sum_le_sum (s := A) fun x _ => Finset.sum_le_sum (s := B) fun y _ => h x y
      simpa only [between,rectangle,Nat.cast_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
        nsmul_eq_mul,mul_one,left,right] using estimate
    simp only [load,branchLoad,BranchDecompositions.BinaryTree.leaves,List.length_append,Nat.cast_add,Nat.cast_max]
    change (between m A B : ℚ) + max _ _ ≤ c * (rectangle w A B + max _ _) + _
    rw [mul_add]
    have lmax := mul_le_mul_of_nonneg_left (le_max_left (branchLoad w l) (branchLoad w r)) hc
    have rmax := mul_le_mul_of_nonneg_left (le_max_right (branchLoad w l) (branchLoad w r)) hc
    have prod : 0 ≤ (l.leaves.length : ℚ)*r.leaves.length := by positivity
    rw [add_max]
    apply max_le <;> nlinarith only [cross, il hl, ir hr, lmax, rmax, prod,
      sq_nonneg (l.leaves.length : ℚ),sq_nonneg (r.leaves.length : ℚ)]

end
end Lax113256Proofs.WeightedHierarchy
