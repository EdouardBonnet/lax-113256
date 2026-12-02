import Lax113256.RoundedPower
import Lax113256Proofs.Rounding
import Lax113256Proofs.PowerCuts
import Mathlib.Tactic

namespace Lax113256Proofs.CartesianPower

open Lax641446.FiniteCuts Lax641446.GapReduction Lax641446.Clusters Lax113256.Hierarchies

/--
---
conclusion: Lax113256.CartesianPower.reduction
---
Use the numbered rounded power and its hierarchy. For an arbitrary cut, apply product soundness to its Boolean coloring of the tuples. Rounding each multiplicity upward preserves the lower bound.
-/
theorem reduction (h : ℕ) (_hh : 0 < h) (W : ℚ) (J : Formula → Graph)
    (time : Polytime encodeFormula encodeGraph J) (weight : ∀ F, totalWeight (J F) ≤ W) :
  ∃ M : Formula → Multigraph, Polytime encodeFormula Multigraph.bits M ∧ Multigraph.BoundedEdges M ∧ ∀ F,
    h ≤ (M F).n ∧
    (Lax641446.ReweightedInstances.Yes (J F) → HasLoad (M F).multiplicity (40002 * (M F).n^2)) ∧
    (Lax641446.ReweightedInstances.No h (J F) → Lax113256.CartesianPower.Expands h (M F)) := by
  obtain ⟨d,hd,big,box⟩ := Lax113256.RoundedPower.dimension h W
  obtain ⟨M,compute,make⟩ := Lax113256.RoundedPower.construct d hd J time
  refine ⟨M,compute,⟨⌈(d : ℚ)*W+1⌉₊,?_⟩,?_⟩
  · intro F
    obtain ⟨e,edges⟩ := make F
    have bound := Lax113256.RoundedPower.edge_count (J F) d (M F) e edges
    rw [mul_comm (↑⌈(d : ℚ)*W+1⌉₊ : ℚ)]
    exact bound.trans (mul_le_mul_of_nonneg_left
      ((add_le_add (mul_le_mul_of_nonneg_left (weight F) (Nat.cast_nonneg d)) (le_refl (1 : ℚ))).trans
        (Nat.le_ceil _)) (sq_nonneg _))
  intro F
  obtain ⟨e,edges⟩ := make F
  have size : (J F).n^d = (M F).n := by
    simpa only [Lax113256Proofs.PowerCuts.tuple_card,Fintype.card_fin] using Fintype.card_congr e
  refine ⟨big.trans ((Nat.pow_le_pow_left (J F).two_le d).trans_eq size),?_,?_⟩
  · intro yes
    obtain ⟨t,valid,tree⟩ := Lax113256.RoundedPower.coordinate_splits (J F) W d hd (weight F) (M F) e edges yes
    refine ⟨t,valid,?_⟩
    have geom := geom_sum_mul_neg Lax113256.RoundedPower.q d
    have qpos : 0 ≤ Lax113256.RoundedPower.q := by norm_num [Lax113256.RoundedPower.q]
    have hgeom : ∑ i ∈ Finset.range d, Lax113256.RoundedPower.q^i ≤ 40000 := by
      have qval : 1-Lax113256.RoundedPower.q = 1/40000 := by norm_num [Lax113256.RoundedPower.q]
      rw [qval] at geom
      linarith [pow_nonneg qpos d]
    have budget := add_le_add hgeom box
    have scale := mul_le_mul_of_nonneg_left budget (show (0:ℚ) ≤ ((M F).n:ℚ)^2 by positivity)
    have maxLoad : (load (M F).multiplicity t : ℚ) ≤ 40002*((M F).n:ℚ)^2 := by linarith only [tree,scale]
    exact_mod_cast maxLoad
  · intro no S
    obtain ⟨f,count,rounded⟩ := Lax113256Proofs.Rounding.numbered_cut (J F) d (M F) e edges S
    have b := (Lax113256.PowerCuts.sound (J F) h no d f).trans rounded
    rw [count,← mul_assoc] at b
    exact_mod_cast b

end Lax113256Proofs.CartesianPower
