import Lax113256.PowerCuts
import Mathlib.Tactic

namespace Lax113256Proofs.PowerCuts

open Lax641446.FiniteCuts Lax641446.Clusters Lax113256.PowerCuts

private theorem cross_triangle (a b c : Bool) : cross a c ≤ cross a b + cross b c := by
  cases a <;> cases b <;> cases c <;> norm_num [cross]

private theorem product_bound {A B : Type} [Fintype A] [Fintype B] (f : A × B → Bool) :
    pairs f ≤ Fintype.card B * (∑ x : B, pairs (fun i : A => f (i,x))) +
      Fintype.card A * (∑ i : A, pairs (fun x : B => f (i,x))) := by
  let left (i : A) (x : B) (j : A) := cross (f (i,x)) (f (j,x))
  let right (x : B) (j : A) (y : B) := cross (f (j,x)) (f (j,y))
  change (∑ u : A × B, ∑ v : A × B, cross (f u) (f v)) ≤ _
  simp only [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, ∑ x, ∑ j, ∑ y, (left i x j + right x j y) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum fun y _ => cross_triangle _ (f (j,x)) _
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
      congr 1
      · congr 1
        exact Finset.sum_comm
      · congr 1
        exact Finset.sum_comm

private theorem base_bound (J : Graph) (h : ℕ) (negative : Lax641446.ReweightedInstances.No h J)
    (f : Fin J.n → Bool) : h * pairs f ≤ (J.n : ℚ)^2 * weighted J f := by
  let S := Finset.univ.filter fun u => f u = true
  have comp : Finset.univ \ S = Finset.univ.filter (fun v => f v = false) := by ext v; simp [S]
  have restrict (w : Fin J.n → Fin J.n → ℚ) :
      (∑ u, ∑ v, w u v * cross (f u) (f v)) = ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, w u v := by
    rw [comp]
    simp only [S, Finset.sum_filter, cross, ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel,Finset.sum_const_zero]
  have counts : pairs f = demand S := by
    have eq := restrict (fun _ _ => 1)
    simpa [pairs,demand,Finset.card_sdiff_of_subset (Finset.subset_univ S)] using eq
  have wt : weighted J f = J.cutCapacity S := restrict J.capacity
  rw [counts,wt,mul_comm ((J.n : ℚ)^2)]
  exact (div_le_iff₀ (sq_pos_of_pos (by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) J.two_le))).mp (negative S)

theorem tuple_card (n d : ℕ) : Fintype.card (Tuple n d) = n^d := by
  induction d with
  | zero => exact (Fintype.card_unique : Fintype.card Unit = 1)
  | succ d ih => change Fintype.card (Fin n × Tuple n d) = _; simp [ih,pow_succ,Nat.mul_comm]

/--
---
conclusion: Lax113256.PowerCuts.sound
---
Split off the first coordinate. A separated ordered pair crosses when its first coordinate changes or when its remaining coordinates change. Summing that inequality and applying the base bound on each fiber gives the induction.
-/
theorem sound (J : Graph) (h : ℕ) (negative : Lax641446.ReweightedInstances.No h J)
    (d : ℕ) (f : Tuple J.n d → Bool) :
    h * pairs f ≤ (J.n : ℚ)^(d+1) * fibers J d f := by
  induction d with
  | zero =>
    change (h:ℚ) * @pairs Unit _ f ≤ _ * 0
    simp [pairs,cross]
  | succ d ih =>
    have pair := product_bound (A := Fin J.n) (B := Tuple J.n d) f
    rw [tuple_card,Fintype.card_fin] at pair
    push_cast at pair
    let a := ∑ x : Tuple J.n d, pairs (fun i => f (i,x))
    let b := ∑ i : Fin J.n, pairs (fun x => f (i,x))
    let a' := ∑ x : Tuple J.n d, weighted J (fun i => f (i,x))
    let b' := ∑ i : Fin J.n, fibers J d (fun x => f (i,x))
    have ha : h*a ≤ (J.n:ℚ)^2*a' := by
      dsimp [a,a']; rw [Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => base_bound J h negative _
    have hb : h*b ≤ (J.n:ℚ)^(d+1)*b' := by
      dsimp [b,b']; rw [Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => ih _
    change _ ≤ (J.n:ℚ)^(d+1+1)*(a'+b')
    calc
      _ ≤ (h:ℚ)*((J.n:ℚ)^d*a+J.n*b) := mul_le_mul_of_nonneg_left pair (by positivity)
      _ = (J.n:ℚ)^d*(h*a)+J.n*(h*b) := by ring
      _ ≤ (J.n:ℚ)^d*((J.n:ℚ)^2*a')+J.n*((J.n:ℚ)^(d+1)*b') :=
        add_le_add (mul_le_mul_of_nonneg_left ha (by positivity)) (mul_le_mul_of_nonneg_left hb (by positivity))
      _ = _ := by ring

end Lax113256Proofs.PowerCuts
