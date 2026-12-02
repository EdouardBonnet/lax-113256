import Lax113256.LayoutBounds
import Lax113256.WidthBounds
import Mathlib.Tactic

namespace Lax113256Proofs.LayoutBounds

open Lax113256.Hierarchies Lax113256.WidthInstances Lax113256.LayoutParameters Lax113256.LayoutBounds

private theorem prefix_card {n : ℕ} {l : List (Fin n)} (order : Order l) (i : ℕ) (hi : i ≤ n) :
    (l.take i).toFinset.card = i := by
  have len : l.length = n := by simpa using order.length_eq
  have nd := order.nodup_iff.mpr (List.nodup_finRange n)
  rw [List.toFinset_card_of_nodup (nd.take : (l.take i).Nodup), List.length_take, len, Nat.min_eq_left hi]

private theorem small_prefixes (G : CubicGraph) (b : ℕ) (tree : HasLoad (unitWeight G) b) :
    ∃ l : List (Fin G.n), Order l ∧ ∀ i : ℕ, cut G (l.take i).toFinset ≤ b := by
  let widths : Set ℕ := {k | ∃ l : List (Fin G.n), Order l ∧ ∀ i : ℕ, cut G (l.take i).toFinset ≤ k}
  have has : widths.Nonempty := by
    refine ⟨Finset.univ.sup (cut G),List.finRange G.n,List.Perm.refl _,?_⟩
    intro i; exact Finset.le_sup (f := cut G) (Finset.mem_univ _)
  obtain ⟨l,o,p⟩ := Nat.sInf_mem has
  exact ⟨l,o,fun i => (p i).trans (Lax113256.WidthBounds.order_bound G b tree)⟩

private theorem mid_arithmetic {n H D t : ℕ} (hn : 2 ≤ n)
    (h : H*(n/2)*(n-n/2) ≤ D*n^2*t) : H ≤ 8*D*t := by
  have ha : n ≤ 4*(n/2) := by omega
  have hb : n ≤ 2*(n-n/2) := by omega
  have p := Nat.mul_le_mul ha hb
  have q := Nat.mul_le_mul_left H p
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n^2 by positivity)
  nlinarith only [q,h]

/--
---
conclusion: Lax113256.LayoutBounds.middle_cut
---
The middle prefix of the low-cutwidth order is a bisection. Conversely every middle cut separates at least one eighth of the square of the order in vertex pairs.
-/
theorem middle_cut : Estimates .minimumBisection := by
  constructor
  · intro G b tree
    obtain ⟨l,order,le⟩ := small_prefixes G b tree
    have ub : bisection G ≤ b := Nat.sInf_le ⟨(l.take (G.n/2)).toFinset,
      prefix_card order _ (Nat.div_le_self ..),le _⟩
    simp only [Parameter.value, scale, Nat.cast_one, one_mul]
    exact_mod_cast (by omega : bisection G ≤ b+2)
  · intro G H D hn _ hD _ expand
    let mid := (List.finRange G.n).take (G.n/2)
    have has : {k : ℕ | ∃ S : Side G.n, S.card = G.n/2 ∧ cut G S ≤ k}.Nonempty :=
      ⟨_,mid.toFinset,prefix_card (List.Perm.refl (List.finRange _)) _ (Nat.div_le_self ..),le_rfl⟩
    obtain ⟨S,size,le⟩ := Nat.sInf_mem has
    change cut G S ≤ bisection G at le
    have est := expand S; rw [size] at est
    have small := (mid_arithmetic hn est).trans (Nat.mul_le_mul_left (8*D) le)
    simp only [Parameter.value, scale, Nat.cast_one, mul_one]
    have bnd : (H:ℝ) ≤ 8*D*(bisection G:ℝ) := by exact_mod_cast small
    nlinarith [mul_nonneg (show (0:ℝ) ≤ D by positivity) (show (0:ℝ) ≤ bisection G by positivity)]

private theorem prefix_sum (n : ℕ) :
    6*(∑ i ∈ Finset.range n, (i:ℚ)*((n:ℚ)-i)) = (n:ℚ)^3-n := by
  have general (k : ℕ) :
      6*(∑ i ∈ Finset.range k, (i:ℚ)*((n:ℚ)-i)) = (k:ℚ)*(k-1)*(3*n-2*k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]; push_cast; linear_combination ih
  rw [general]; ring

/--
---
conclusion: Lax113256.LayoutBounds.sum_of_cuts
---
Sum the expansion inequality at each prefix. The sum of the separated pair counts is $(n^3-n)/6$, independently of the vertex order. The positive case uses one order with every prefix cut at most the branch load.
-/
theorem sum_of_cuts : Estimates .minimumLinearArrangement := by
  constructor
  · intro G b tree
    obtain ⟨l,order,le⟩ := small_prefixes G b tree
    have cost : (∑ i ∈ Finset.range G.n, cut G (l.take i).toFinset) ≤ G.n*b := by
      simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.range G.n) => le i)
    have ub : arrangement G ≤ G.n*b := Nat.sInf_le ⟨l,order,cost⟩
    change (arrangement G:ℝ) ≤ (max 1 G.n : ℕ)*(b+2)
    exact_mod_cast ub.trans (Nat.mul_le_mul (le_max_right 1 _) (Nat.le_add_right _ 2))
  · intro G H D hn _ hD _ expand
    let n := G.n
    let cost (l : List (Fin n)) := ∑ i ∈ Finset.range n, cut G (l.take i).toFinset
    have has : {k : ℕ | ∃ l : List (Fin n), Order l ∧ cost l ≤ k}.Nonempty :=
      ⟨_,List.finRange n,List.Perm.refl _,le_rfl⟩
    obtain ⟨l,order,le⟩ := Nat.sInf_mem has
    change cost l ≤ arrangement G at le
    have atPrefix (i : ℕ) (hi : i ∈ Finset.range n) :
        (H:ℚ)*((i:ℚ)*(n-i)) ≤ ((D:ℚ)*n^2)*(cut G (l.take i).toFinset : ℚ) := by
      have hi' := (Finset.mem_range.mp hi).le
      have e := expand (l.take i).toFinset
      rw [prefix_card order i hi'] at e
      have q : (H:ℚ)*i*((n-i : ℕ):ℚ) ≤ (D:ℚ)*n^2*cut G (l.take i).toFinset := by exact_mod_cast e
      rwa [Nat.cast_sub hi',mul_assoc (H:ℚ)] at q
    have sum := Finset.sum_le_sum atPrefix
    rw [← Finset.mul_sum,← Finset.mul_sum,← Nat.cast_sum] at sum
    change (H:ℚ)*_ ≤ ((D:ℚ)*n^2)*(cost l:ℚ) at sum
    have total := sum.trans (mul_le_mul_of_nonneg_left (show (cost l:ℚ) ≤ arrangement G by exact_mod_cast le) (by positivity))
    have id := prefix_sum n
    have hnq : (2:ℚ) ≤ n := by exact_mod_cast hn
    have npos : (0:ℚ) < n := by linarith
    have square : (2:ℚ) ≤ (n:ℚ)^2 := by nlinarith [sq_nonneg ((n:ℚ)-1)]
    have third : (n:ℚ)^3 ≤ 2*((n:ℚ)^3 - n) := by nlinarith [mul_le_mul_of_nonneg_left square npos.le]
    have times := mul_le_mul_of_nonneg_left third (show (0:ℚ) ≤ H by positivity)
    rw [← id] at times
    have bound : (H:ℚ)*n ≤ 12*D*arrangement G := by
      apply (le_of_mul_le_mul_right _ (sq_pos_of_pos npos) : _ ≤ _)
      nlinarith only [times,total]
    have realBound : (H:ℝ)*G.n ≤ 12*D*arrangement G := by exact_mod_cast bound
    change (H:ℝ)*(max 1 G.n : ℕ) ≤ 1000*D*((arrangement G:ℝ)+(max 1 G.n : ℕ))
    rw [max_eq_right (by omega : 1 ≤ G.n)]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ D by positivity) (show (0:ℝ) ≤ arrangement G by positivity),
      mul_nonneg (show (0:ℝ) ≤ D by positivity) (show (0:ℝ) ≤ G.n by positivity)]

end Lax113256Proofs.LayoutBounds
