import Lax113256.RoundedPower
import Lax113256Proofs.PowerCuts
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

namespace Lax113256Proofs.Rounding

open Lax641446.FiniteCuts Lax113256.RoundedPower Lax113256.Hierarchies Lax113256.PowerCuts
open Filter

theorem raw_nonnegative (J : Graph) (d : ℕ) (x y : Tuple J.n d) : 0 ≤ rawEdge J d x y := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    obtain ⟨i,x⟩ := x
    obtain ⟨j,y⟩ := y
    simp only [rawEdge]
    exact add_nonneg (by split <;> first | exact J.nonnegative _ _ | exact le_rfl)
      (by split <;> first | exact ih _ _ | exact le_rfl)

private theorem total_raw (J : Graph) (d : ℕ) :
    (J.n : ℚ) * (∑ x, ∑ y, rawEdge J d x y) =
      d * (J.n : ℚ)^d * (2 * Lax641446.Clusters.totalWeight J) := by
  classical
  induction d with
  | zero => simp [rawEdge]
  | succ d ih =>
    let mass := ∑ x, ∑ y, J.capacity x y
    let prev := ∑ x, ∑ y, rawEdge J d x y
    have recur : (∑ x, ∑ y, rawEdge J (d+1) x y) = (J.n : ℚ)^d * mass + J.n * prev := by
      change (∑ x : Fin J.n × Tuple J.n d, ∑ y : Fin J.n × Tuple J.n d, _) = _
      simp only [Fintype.sum_prod_type,rawEdge,Finset.sum_add_distrib]
      congr 1
      · simp [mass, Lax113256Proofs.PowerCuts.tuple_card, ← Finset.mul_sum]
      · simp [prev,Finset.sum_ite_irrel]
    have hmass : mass = 2 * Lax641446.Clusters.totalWeight J := by
      unfold mass Lax641446.Clusters.totalWeight
      ring
    rw [recur,hmass]
    change (J.n : ℚ)*prev = _ at ih
    push_cast
    rw [pow_succ]
    linear_combination (J.n : ℚ) * ih

/--
---
conclusion: Lax113256.RoundedPower.edge_count
---
Each coordinate supplies one copy of the base capacity matrix for every choice of the other coordinates. Rounding up adds at most one per ordered pair. Dividing the matrix sum by 2 counts parallel edges with their multiplicities.
-/
theorem edge_count (J : Graph) (d : ℕ) (M : Multigraph) (e : Tuple J.n d ≃ Fin M.n)
    (edges : Numbered J d M e) :
    M.edgeCount ≤ (M.n : ℚ)^2 * (d * Lax641446.Clusters.totalWeight J + 1) := by
  classical
  have order : Fintype.card (Tuple J.n d) = M.n := by simpa using Fintype.card_congr e
  have size : (J.n : ℚ)^d = M.n := by exact_mod_cast (Lax113256Proofs.PowerCuts.tuple_card _ _).symm.trans order
  have bound := Finset.sum_le_sum (s := (Finset.univ : Finset (Tuple J.n d))) fun x _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset (Tuple J.n d))) fun y _ =>
      (Nat.ceil_lt_add_one (mul_nonneg (pow_nonneg (Nat.cast_nonneg J.n) (d+1)) (raw_nonnegative J d x y))).le
  have transport : (∑ x, ∑ y, (M.multiplicity (e x) (e y) : ℚ)) =
      ∑ u, ∑ v, (M.multiplicity u v : ℚ) :=
    Fintype.sum_equiv e _ _ fun x => e.sum_comp (fun v => (M.multiplicity (e x) v : ℚ))
  unfold Numbered at edges
  simp_rw [← edges] at bound
  rw [transport] at bound
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, order] at bound
  have total := total_raw J d
  rw [size] at total
  rw [pow_succ,size,mul_assoc,total] at bound
  unfold Multigraph.edgeCount
  nlinarith only [bound, sq_nonneg (M.n : ℚ)]

/--
---
conclusion: Lax113256.RoundedPower.dimension
---
The sequence $(k+1)Wq^k$ tends to zero. Take $k$ beyond both its eventual bound and the requested gap, then use $d=k+1$.
-/
theorem dimension (h : ℕ) (W : ℚ) :
    ∃ d : ℕ, 0 < d ∧ h ≤ 2^d ∧ (d:ℚ)*W*q^(d-1) ≤ 1 := by
  let z := (q : ℝ)
  have hz : 0 ≤ z := by norm_num [z,q]
  have hz' : z < 1 := by norm_num [z,q]
  have a := tendsto_self_mul_const_pow_of_lt_one hz hz'
  have b := tendsto_pow_atTop_nhds_zero_of_lt_one hz hz'
  have limit : Tendsto (fun k : ℕ => ((k:ℝ)+1)*(W:ℝ)*z^k) atTop (nhds 0) := by
    have c := (a.add b).mul_const (W:ℝ)
    have eqf : (fun k : ℕ => ((k:ℝ)+1)*(W:ℝ)*z^k) =
        fun k : ℕ => ((k:ℝ)*z^k+z^k)*(W:ℝ) := by funext k; ring
    rw [eqf]
    simpa only [add_zero,zero_mul] using c
  obtain ⟨k,ok⟩ := eventually_atTop.mp (limit.eventually_le_const (by norm_num : (0:ℝ)<1))
  let m := max k h
  refine ⟨m+1,Nat.succ_pos _,(le_max_right k h).trans ((Nat.le_succ m).trans (Nat.lt_two_pow_self).le),?_⟩
  have le := ok m (le_max_left k h)
  simp only [Nat.add_sub_cancel]
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact le

private theorem rectangle {n : ℕ} (w : Fin n → Fin n → ℚ) (S : Side n) :
    (∑ u, ∑ v, w u v * cross (decide (u ∈ S)) (decide (v ∈ S))) =
    ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, w u v := by
  classical
  have hs : Finset.univ.filter (fun u : Fin n => u ∈ S) = S := by ext; simp
  have hc : Finset.univ \ S = Finset.univ.filter (fun v => v ∉ S) := by ext; simp
  rw [hc]
  conv_rhs => arg 2; intro u; rw [Finset.sum_filter]
  conv_rhs => rw [← hs,Finset.sum_filter]
  simp only [hs,cross,decide_eq_true_eq,decide_eq_false_iff_not,ite_and,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_irrel,Finset.sum_const_zero]

private theorem fiber_sum (J : Graph) (d : ℕ) (f : Tuple J.n d → Bool) :
    (∑ u, ∑ v, rawEdge J d u v * cross (f u) (f v)) = fibers J d f := by
  classical
  induction d with
  | zero => change (∑ u : Unit, ∑ v : Unit, 0 * cross (f u) (f v)) = 0; simp
  | succ d ih =>
    change (∑ u : Fin J.n × Tuple J.n d, ∑ v : Fin J.n × Tuple J.n d, _) = _
    simp only [Fintype.sum_prod_type,rawEdge,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib]
    dsimp only [fibers,weighted]
    congr 1
    · rw [Finset.sum_comm]
      simp
    · simp [ih]

theorem numbered_cut (J : Graph) (d : ℕ) (M : Multigraph) (e : Tuple J.n d ≃ Fin M.n)
    (edges : Numbered J d M e) (S : Side M.n) :
    ∃ f : Tuple J.n d → Bool, pairs f = (S.card:ℚ)*((M.n-S.card : ℕ):ℚ) ∧
      (J.n:ℚ)^(d+1)*fibers J d f ≤ (boundary M.multiplicity S:ℚ) := by
  let g := fun v : Fin M.n => decide (v ∈ S)
  let f := fun x => g (e x)
  have transport (w : Fin M.n → Fin M.n → ℚ) :
      (∑ x, ∑ y, w (e x) (e y)*cross (f x) (f y)) =
      ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, w u v := by
    rw [← rectangle]
    exact Fintype.sum_equiv e _ _ (fun x => e.sum_comp (fun v => w (e x) v * cross (g (e x)) (g v)))
  refine ⟨f,?_,?_⟩
  · simpa [pairs,Finset.card_sdiff_of_subset (Finset.subset_univ S)] using transport (fun _ _ => 1)
  · rw [← fiber_sum,Finset.mul_sum]
    calc
      _ ≤ ∑ x, ∑ y, (M.multiplicity (e x) (e y) : ℚ)*cross (f x) (f y) := by
        apply Finset.sum_le_sum; intro x _; rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro y _; rw [← mul_assoc,edges]
        apply mul_le_mul_of_nonneg_right (Nat.le_ceil _)
        unfold cross; split <;> norm_num
      _ = _ := by
        rw [transport (fun u v => (M.multiplicity u v:ℚ))]
        simp [boundary,between]

end Lax113256Proofs.Rounding
