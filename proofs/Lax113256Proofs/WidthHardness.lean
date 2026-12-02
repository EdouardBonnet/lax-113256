import Lax113256.WidthHardness
import Lax113256.WidthBounds
import Lax113256.CubicReplacement
import Mathlib.Tactic

namespace Lax113256Proofs.WidthHardness

open Lax641446.GapReduction Lax113256.WidthInstances Lax183560.TreeDepth Lax228581.Treewidth

/--
---
conclusion: Lax113256.WidthHardness.hardness
---
Choose $h>49D(r(C+1)+1)$ before constructing any instance. A satisfying assignment gives a branch load at most $Cs$. A negative instance forces $hs\le49D(\operatorname{tw}(G)+1)$, which puts treewidth strictly above $r(Cs+1)$.
-/
theorem hardness (r : ℝ) (hr : 1 < r) :
  ∃ R : Formula → Lax113256.WidthInstances.Instance, Polytime encodeFormula Instance.bits R ∧ ∀ F,
    (Satisfiable F → max (treedepth (R F).G.graph) (cutwidth (R F).G) ≤ (R F).k) ∧
    (¬ Satisfiable F → r * (R F).k < (treewidth (R F).G.graph : ℝ)) := by
  obtain ⟨C,D,hC,hD,make⟩ := Lax113256.CubicReplacement.replacement
  obtain ⟨h,margin⟩ := exists_nat_gt (49*(D:ℝ)*(r*(C+1)+1))
  have hr' : 0 < r := lt_trans zero_lt_one hr
  have hpos : 0 < h := by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 49*D*(r*(C+1)+1)) margin)
  obtain ⟨W,J,timeJ,base⟩ := Lax641446.ReweightedInstances.reduction h hpos
  obtain ⟨M,timeM,bounded,power⟩ := Lax113256.CartesianPower.reduction h hpos W J timeJ (fun F => (base F).1)
  obtain ⟨R,timeR,output⟩ := make h hpos M timeM bounded (fun F => (power F).1)
  refine ⟨R,timeR,?_⟩
  intro F
  let s := (M F).n^2
  have hs : 0 < s := pow_pos (hpos.trans_le (power F).1) _
  obtain ⟨hk,order,yes,no⟩ := output F
  constructor
  · intro sat
    have tree := yes ((power F).2.1 ((base F).2.1 sat))
    rw [hk]
    exact max_le (Lax113256.WidthBounds.depth_bound _ _ tree)
      ((Lax113256.WidthBounds.order_bound _ _ tree).trans (Nat.le_succ _))
  · intro unsat
    have exp := no ((power F).2.2 ((base F).2.2 unsat))
    have bound := Lax113256.WidthBounds.tree_bound (R F).G (h*s) D (Nat.mul_pos hpos hs) hD order exp
    have hsR : (1:ℝ) ≤ s := by exact_mod_cast hs
    have hDR : (0:ℝ) < 49*D := by positivity
    have boundR : (h:ℝ)*s ≤ (49*(D:ℝ))*((treewidth (R F).G.graph : ℝ)+1) := by exact_mod_cast bound
    have lower := mul_lt_mul_of_pos_right margin (show (0:ℝ) < s by exact_mod_cast hs)
    have pad : r*((C:ℝ)*s+1)+1 ≤ (r*(C+1)+1)*s := by nlinarith [mul_le_mul_of_nonneg_left hsR hr'.le]
    have strict : (49*(D:ℝ))*(r*((C:ℝ)*s+1)+1) < (49*(D:ℝ))*((treewidth (R F).G.graph : ℝ)+1) := by
      apply (mul_le_mul_of_nonneg_left pad hDR.le).trans_lt
      nlinarith only [lower,boundR]
    change (R F).k = C*s+1 at hk
    rw [hk]
    push_cast
    linarith only [(lt_of_mul_lt_mul_left strict (by positivity))]

end Lax113256Proofs.WidthHardness
