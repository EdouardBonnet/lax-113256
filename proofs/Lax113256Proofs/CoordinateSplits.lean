import Lax113256Proofs.WeightedHierarchy
import Lax113256Proofs.Rounding

namespace Lax113256Proofs.CoordinateSplits

open Lax183560 Lax641446.FiniteCuts Lax641446.Clusters Lax113256.Hierarchies
open Lax113256.PowerCuts Lax113256.RoundedPower Lax113256Proofs.WeightedHierarchy

noncomputable section
open scoped Classical

private def productWeight {P Q : Type} (f : P → P → ℚ) (g : Q → Q → ℚ)
    (x y : P × Q) : ℚ :=
  (if x.2 = y.2 then f x.1 y.1 else 0) + (if x.1 = y.1 then g x.2 y.2 else 0)

private def child {P I T V : Type} (e : P × (I × T) ↪ V) (S : Finset I) :
    ((P × ↥S) × T) ↪ V where
  toFun x := e (x.1.1,(x.1.2.val,x.2))
  inj' := by
    rintro ⟨⟨p,i⟩,x⟩ ⟨⟨r,j⟩,y⟩ h
    simpa only [Prod.mk.injEq,Subtype.ext_iff,and_assoc] using e.injective h

private def region {A V : Type} [Fintype A] (e : A ↪ V) : Finset V := Finset.univ.map e

private theorem child_regions {P I T V : Type} [Fintype P] [Fintype I] [Fintype T]
    [DecidableEq I] [DecidableEq V] (e : P × (I × T) ↪ V) (S : Finset I) :
    let R := Finset.univ \ S
    Disjoint (region (child e S)) (region (child e R)) ∧
      region (child e S) ∪ region (child e R) = region e := by
  intro R
  have ex {A : Type} [Fintype A] (f : A ↪ V) (v : V) :
      v ∈ region f ↔ ∃ a, f a = v := by simp [region]
  constructor
  · apply Finset.disjoint_left.mpr
    intro v hl hr
    obtain ⟨⟨⟨p,i⟩,x⟩,rfl⟩ := (ex _ _).mp hl
    obtain ⟨⟨⟨p',j⟩,x'⟩,h⟩ := (ex _ _).mp hr
    have eq := e.injective h
    have same := congrArg (fun z : P × (I × T) => z.2.1) eq
    change (j : I) = (i : I) at same
    exact (Finset.mem_sdiff.mp j.property).2 (same.symm ▸ i.property)
  · ext v
    simp only [Finset.mem_union,ex]
    constructor
    · rintro (⟨a,rfl⟩ | ⟨a,rfl⟩) <;> exact ⟨_, rfl⟩
    · rintro ⟨⟨p,i,x⟩,rfl⟩
      by_cases h : i ∈ S
      · exact Or.inl ⟨((p,⟨i,h⟩),x),rfl⟩
      · exact Or.inr ⟨((p,⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩⟩),x),rfl⟩

private theorem full_product {P Q : Type} [Fintype P] [Fintype Q]
    (f : P → P → ℚ) (g : Q → Q → ℚ) :
    internal (productWeight f g) Finset.univ =
      Fintype.card Q * internal f Finset.univ + Fintype.card P * internal g Finset.univ := by
  unfold internal rectangle
  simp only [Fintype.sum_prod_type,productWeight,Finset.sum_add_distrib]
  have one : (∑ p : P, ∑ x : Q, ∑ r : P, ∑ y : Q, if x = y then f p r else 0) =
      Fintype.card Q * (∑ p, ∑ r, f p r) := by simp [← Finset.mul_sum]
  have two : (∑ p : P, ∑ x : Q, ∑ r : P, ∑ y : Q, if p = r then g x y else 0) =
      Fintype.card P * (∑ x, ∑ y, g x y) := by simp [Finset.sum_ite_irrel]
  rw [one,two]
  ring

private theorem restriction_mass (J : Graph) (S : Side J.n) :
    internal (fun i j : ↥S => J.capacity i j) Finset.univ ≤ totalWeight J := by
  unfold internal rectangle totalWeight
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp_rw [Finset.sum_coe_sort]
  rw [Finset.sum_coe_sort S (fun x => ∑ y ∈ S, J.capacity x y)]
  calc
    _ ≤ ∑ x ∈ S, ∑ y, J.capacity x y := Finset.sum_le_sum fun x _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun y _ _ => J.nonnegative x y)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun x _ _ => Finset.sum_nonneg fun y _ => J.nonnegative x y)

private theorem restriction_weights {P V : Type} (J : Graph) (k : ℕ) (w : V → V → ℚ)
    (e : P × Tuple J.n (k+1) ↪ V) (f : P → P → ℚ)
    (compatible : ∀ x y, w (e x) (e y) = productWeight f (rawEdge J (k+1)) x y) (S : Side J.n) :
    ∀ x y, w (child e S x) (child e S y) =
      productWeight (productWeight f (fun i j : ↥S => J.capacity i j)) (rawEdge J k) x y := by
  rintro ⟨⟨p,i⟩,x⟩ ⟨⟨r,j⟩,y⟩
  change w (e (p,(↑i,x))) (e (r,(↑j,y))) = _
  rw [compatible]
  by_cases hp : p = r <;> by_cases hi : i.val = j.val <;> by_cases ht : x = y <;>
    simp [productWeight,rawEdge,Prod.mk.injEq,Subtype.ext_iff,hp,hi,ht,add_assoc] <;>
    intro he <;> first
      | exact False.elim (he rfl)
      | exact False.elim (hi (congrArg (fun z : Fin J.n × Tuple J.n k => z.1) he))
      | exact False.elim (ht (congrArg (fun z : Fin J.n × Tuple J.n k => z.2) he))

private theorem split_cost {P V : Type} [Fintype P] (J : Graph) (k : ℕ) (w : V → V → ℚ)
    (e : P × Tuple J.n (k+1) ↪ V) (f : P → P → ℚ)
    (compatible : ∀ x y, w (e x) (e y) = productWeight f (rawEdge J (k+1)) x y) (S : Side J.n) :
    rectangle w (region (child e S)) (region (child e (Finset.univ \ S))) =
      (Fintype.card P : ℚ) * (J.n : ℚ)^k * J.cutCapacity S := by
  let R := Finset.univ \ S
  have entry (p r : P) (i : ↥S) (j : ↥R) (x y : Tuple J.n k) :
      w (child e S ((p,i),x)) (child e R ((r,j),y)) =
        if p = r then (if x = y then J.capacity i j else 0) else 0 := by
    have diff : i.val ≠ j.val := fun h => (Finset.mem_sdiff.mp j.property).2 (h ▸ i.property)
    change w (e (p,(↑i,x))) (e (r,(↑j,y))) = _
    rw [compatible]
    by_cases hp : p = r <;> by_cases ht : x = y <;> simp [productWeight,rawEdge,diff,hp,ht] <;>
      intro he <;> exact False.elim (diff (congrArg (fun z : Fin J.n × Tuple J.n k => z.1) he))
  change rectangle w (region (child e S)) (region (child e R)) = _
  simp only [rectangle,region,Finset.sum_map,Fintype.sum_prod_type,entry]
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,
    if_true, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Lax113256Proofs.PowerCuts.tuple_card]
  have base : (∑ i : ↥S, ∑ j : ↥R, J.capacity i j) = J.cutCapacity S := by
    change _ = ∑ i ∈ S, ∑ j ∈ R, J.capacity i j
    simp_rw [Finset.sum_coe_sort R]
    exact Finset.sum_coe_sort S (fun u => ∑ v ∈ R, J.capacity u v)
  simp only [← Finset.mul_sum,base,Nat.cast_pow]
  ring

private theorem extend_mass {P : Type} [Fintype P] (J : Graph) (W : ℚ) (weight : totalWeight J ≤ W)
    (j : ℕ) (S : Side J.n) (size : (S.card : ℚ) ≤ q*J.n) (f : P → P → ℚ)
    (positive : ∀ p r, 0 ≤ f p r) (prefixSize : (Fintype.card P : ℚ) ≤ (q*J.n)^j)
    (prefixMass : internal f Finset.univ ≤ j*W*(q*J.n)^(j-1)) :
    internal (productWeight f (fun i l : ↥S => J.capacity i l)) Finset.univ ≤
      (j+1 : ℕ)*W*(q*J.n)^j := by
  let a := q*(J.n : ℚ)
  have ha : 0 ≤ a := mul_nonneg (by norm_num [q]) (Nat.cast_nonneg _)
  have hw : 0 ≤ W := (div_nonneg (rectangle_nonneg J.nonnegative _ _) (by norm_num : (0:ℚ) ≤ 2)).trans weight
  have nonneg : 0 ≤ internal f Finset.univ := div_nonneg (rectangle_nonneg positive _ _) (by norm_num)
  rw [full_product,Fintype.card_coe]
  have first := mul_le_mul size prefixMass nonneg ha
  have second := mul_le_mul prefixSize ((restriction_mass J S).trans weight)
    (div_nonneg (rectangle_nonneg (fun i l : ↥S => J.nonnegative i l) _ _) (by norm_num)) (pow_nonneg ha j)
  apply (add_le_add first second).trans_eq
  change a*(j*W*a^(j-1))+a^j*W = _
  change _ = (j+1 : ℕ)*W*a^j
  cases j with
  | zero => simp
  | succ j =>
    simp only [Nat.add_sub_cancel,Nat.cast_add_one,pow_succ]
    ring

private theorem build_region (J : Graph) (W : ℚ) (weight : totalWeight J ≤ W) (S : Side J.n)
    (cut : J.cutCapacity S ≤ 1)
    (sides : ∀ B : Side J.n, B = S ∨ B = Finset.univ \ S → B.Nonempty ∧ (B.card : ℚ) ≤ q*J.n)
    {V : Type} [DecidableEq V] (w : V → V → ℚ) (wn : ∀ x y, 0 ≤ w x y)
    (ws : ∀ x y, w x y = w y x) (d : ℕ) :
    ∀ (k j : ℕ), j+k = d → ∀ (P : Type) [Fintype P] [Nonempty P] (f : P → P → ℚ)
      (e : P × Tuple J.n k ↪ V),
      (∀ x y, w (e x) (e y) = productWeight f (rawEdge J k) x y) →
      (∀ p r, 0 ≤ f p r) →
      (Fintype.card P : ℚ) ≤ (q*J.n)^j →
      internal f Finset.univ ≤ j*W*(q*J.n)^(j-1) →
      ∃ t : BranchDecompositions.BinaryTree V, t.Valid (region e) ∧
        branchLoad w t ≤ (J.n : ℚ)^(d-1)*(∑ i ∈ Finset.Ico j d, q^i) + d*W*(q*J.n)^(d-1) := by
  intro k
  induction k with
  | zero =>
    intro j len P _ _ f e compatible _ _ mass
    have ne : (region e).Nonempty := Finset.map_nonempty.mpr (Finset.univ_nonempty (α := P × Unit))
    obtain ⟨t,valid,bound⟩ := terminal_tree w wn ws (region e) ne
    have h : internal w (region e) = internal f Finset.univ := by
      unfold internal rectangle region
      simp only [Finset.sum_map,Fintype.sum_prod_type,compatible]
      simp [productWeight,rawEdge,Lax113256Proofs.PowerCuts.tuple_card]
    have jd : j = d := by omega
    subst j
    exact ⟨t,valid,by simpa [h] using bound.trans (h ▸ mass)⟩
  | succ k ih =>
    intro j len P _ _ f e compatible nn size mass
    let R := Finset.univ \ S
    have qa : 0 ≤ q*(J.n : ℚ) := mul_nonneg (by norm_num [q]) (Nat.cast_nonneg _)
    have sub (B : Side J.n) (choice : B = S ∨ B = R) :
        ∃ t : BranchDecompositions.BinaryTree V, t.Valid (region (child e B)) ∧
          branchLoad w t ≤ (J.n : ℚ)^(d-1)*(∑ i ∈ Finset.Ico (j+1) d, q^i) + d*W*(q*J.n)^(d-1) := by
      obtain ⟨nonempty,small⟩ := sides B choice
      let _ : Nonempty ↥B := nonempty.to_subtype
      apply ih (j+1) (by omega) (P × ↥B) (productWeight f (fun i l : ↥B => J.capacity i l)) (child e B)
      · exact restriction_weights J k w e f compatible B
      · intro x y
        unfold productWeight
        exact add_nonneg (by split <;> first | exact nn _ _ | exact le_rfl)
          (by split <;> first | exact J.nonnegative _ _ | exact le_rfl)
      · rw [Fintype.card_prod,Fintype.card_coe,Nat.cast_mul,pow_succ]
        exact mul_le_mul size small (Nat.cast_nonneg _) (pow_nonneg qa j)
      · simpa only [Nat.add_sub_cancel] using extend_mass J W weight j B small f nn size mass
    obtain ⟨l,vl,bl⟩ := sub S (Or.inl rfl)
    obtain ⟨r,vr,br⟩ := sub R (Or.inr rfl)
    obtain ⟨dj,eq⟩ := child_regions e S
    refine ⟨l.fork r,eq ▸ fork_valid vl vr dj,?_⟩
    have cross : rectangle w (region (child e S)) (region (child e R)) ≤ (J.n : ℚ)^(d-1)*q^j := by
      rw [split_cost J k w e f compatible S]
      have step := mul_le_mul_of_nonneg_right size (show 0 ≤ (J.n : ℚ)^k by positivity)
      have b := mul_le_mul step cut
        (show 0 ≤ J.cutCapacity S from Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => J.nonnegative u v)
        (mul_nonneg (pow_nonneg qa j) (pow_nonneg (Nat.cast_nonneg _) k))
      apply b.trans_eq
      rw [show d-1 = j+k by omega,pow_add,mul_pow]
      ring
    change rectangle w l.leaves.toFinset r.leaves.toFinset + max (branchLoad w l) (branchLoad w r) ≤ _
    rw [vl.2,vr.2,Finset.sum_eq_sum_Ico_succ_bot (by omega : j < d) (fun i => q^i),mul_add]
    linarith only [cross,max_le bl br]

private theorem raw_symmetric (J : Graph) (k : ℕ) (x y : Tuple J.n k) :
    rawEdge J k x y = rawEdge J k y x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨i,x⟩ := x
    obtain ⟨j,y⟩ := y
    by_cases h : x = y <;> by_cases g : i = j <;>
      simp [rawEdge,J.symmetric i j,ih x y,h,g,eq_comm]

/--
---
conclusion: Lax113256.RoundedPower.coordinate_splits
---
Split on the balanced cut in each successive coordinate. At depth $j$ the prefix has at most $(q\nu)^j$ choices. Its internal edges have total unscaled weight at most $jW(q\nu)^{j-1}$. After all coordinates have been split, refine the remaining box to singletons. The ceiling error along a branch is at most the square of the order.
-/
theorem coordinate_splits (J : Graph) (W : ℚ) (d : ℕ) (hd : 0 < d) (weight : totalWeight J ≤ W)
    (M : Multigraph) (e : Tuple J.n d ≃ Fin M.n) (edges : Numbered J d M e)
    (yes : Lax641446.ReweightedInstances.Yes J) :
    ∃ t : BranchDecompositions.BinaryTree (Fin M.n), t.Valid Finset.univ ∧
      (load M.multiplicity t : ℚ) ≤ (M.n : ℚ)^2 *
        ((∑ j ∈ Finset.range d, q^j) + d*W*q^(d-1)) + (M.n : ℚ)^2 := by
  obtain ⟨S,⟨hs,hr⟩,cut⟩ := yes
  have small : S.card ≤ J.n := by simpa using S.card_le_univ
  have hS : (J.n : ℚ) ≤ 40000*S.card := by exact_mod_cast hs
  have hR : (J.n : ℚ) ≤ 40000*(J.n-S.card : ℕ) := by exact_mod_cast hr
  rw [Nat.cast_sub small] at hR
  have hn := J.two_le
  have sides (B : Side J.n) (choice : B = S ∨ B = Finset.univ \ S) :
      B.Nonempty ∧ (B.card : ℚ) ≤ q*J.n := by
    rcases choice with rfl | rfl
    · refine ⟨Finset.card_pos.mp (by omega),?_⟩
      unfold q
      linarith only [hR]
    · have card : (Finset.univ \ S).card = J.n-S.card := by
        simp [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
      refine ⟨Finset.card_pos.mp (by rw [card]; omega),?_⟩
      rw [card,Nat.cast_sub small]
      unfold q
      linarith only [hS]
  let w (x y : Fin M.n) := rawEdge J d (e.symm x) (e.symm y)
  let root : Unit × Tuple J.n d ↪ Fin M.n :=
    ⟨fun x => e x.2, fun a b h => Prod.ext (Subsingleton.elim _ _) (e.injective h)⟩
  have root_image : region root = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro v
    exact Finset.mem_map.mpr ⟨((),e.symm v),Finset.mem_univ _,e.apply_symm_apply v⟩
  obtain ⟨t,valid,budget⟩ := build_region J W weight S cut sides w
    (fun x y => Lax113256Proofs.Rounding.raw_nonnegative J d _ _) (fun x y => raw_symmetric J d _ _)
    d d 0 (by omega) Unit (fun _ _ => 0) root
    (by
      rintro ⟨⟨⟩,x⟩ ⟨⟨⟩,y⟩
      change rawEdge J d (e.symm (e x)) (e.symm (e y)) = _
      simp [productWeight])
    (fun _ _ => le_rfl) (by simp) (by simp [internal,rectangle])
  rw [root_image] at valid
  rw [← Finset.range_eq_Ico] at budget
  let c := (J.n : ℚ)^(d+1)
  have hc : 0 ≤ c := pow_nonneg (Nat.cast_nonneg _) _
  have rounded (x y : Fin M.n) : (M.multiplicity x y : ℚ) ≤ c*w x y+1 := by
    have eq := edges (e.symm x) (e.symm y)
    simpa only [e.apply_symm_apply] using
      (show (M.multiplicity (e (e.symm x)) (e (e.symm y)) : ℚ) ≤ c*w x y+1 by
        rw [eq]
        exact (Nat.ceil_lt_add_one (mul_nonneg hc (Lax113256Proofs.Rounding.raw_nonnegative _ _ _ _))).le)
  have total := rounding_load w M.multiplicity c hc rounded t valid.1
  have len : t.leaves.length = M.n := by
    rw [← List.toFinset_card_of_nodup valid.1,valid.2,Finset.card_univ,Fintype.card_fin]
  have size : (J.n : ℚ)^d = M.n := by
    exact_mod_cast (Lax113256Proofs.PowerCuts.tuple_card _ _).symm.trans
      ((Fintype.card_congr e).trans (Fintype.card_fin _))
  have scale : c * (J.n : ℚ)^(d-1) = (M.n : ℚ)^2 := by
    rw [← size,← pow_mul]
    unfold c
    rw [← pow_add]
    congr 1
    omega
  refine ⟨t,valid,?_⟩
  rw [len] at total
  apply total.trans
  apply add_le_add_left
  apply (mul_le_mul_of_nonneg_left budget hc).trans_eq
  rw [← scale,mul_pow]
  ring

end
end Lax113256Proofs.CoordinateSplits
