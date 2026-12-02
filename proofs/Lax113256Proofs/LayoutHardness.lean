import Lax113256.LayoutHardness
import Lax113256.LayoutThreshold
import Lax113256.CubicReplacement
import Mathlib.Tactic

namespace Lax113256Proofs.LayoutHardness

open Lax113256.WidthInstances Lax113256.LayoutParameters Lax113256.LayoutBounds Lax641446.GapReduction

/--
---
conclusion: Lax113256.LayoutHardness.hardness
---
Use the same cubic graph for every objective. After accounting for the order factor in the arrangement cost, a fixed choice of $h$ makes the negative lower bound exceed the positive threshold by the requested factor.
-/
theorem hardness (P : Parameter) (r : ℝ) (hr : 1 < r) :
  ∃ R : Formula → Lax113256.WidthInstances.Instance, Polytime encodeFormula Instance.bits R ∧ ∀ F,
    (Satisfiable F → P.value (R F).G ≤ (R F).k) ∧
    (¬ Satisfiable F → r * (R F).k < P.value (R F).G) := by
  have bounds : Estimates P := by
    by_cases hb : P = .minimumBisection
    · exact hb ▸ middle_cut
    by_cases ha : P = .minimumLinearArrangement
    · exact ha ▸ sum_of_cuts
    exact decomposition_widths P hb ha
  obtain ⟨C,D,hC,hD,make⟩ := Lax113256.CubicReplacement.replacement
  obtain ⟨h,margin⟩ := exists_nat_gt (1000*(D:ℝ)*(r*(C+2)+1)+2)
  have hr' : 0 < r := zero_lt_one.trans hr
  have big : (2:ℝ) < h := by linarith [show 0 < 1000*(D:ℝ)*(r*(C+2)+1) by positivity]
  have hpos : 0 < h := by exact_mod_cast lt_trans (by norm_num : (0:ℝ) < 2) big
  have htwo : 2 ≤ h := by exact_mod_cast big.le
  obtain ⟨W,J,timeJ,base⟩ := Lax641446.ReweightedInstances.reduction h hpos
  obtain ⟨M,timeM,bounded,power⟩ := Lax113256.CartesianPower.reduction h hpos W J timeJ (fun F => (base F).1)
  obtain ⟨R,timeR,output⟩ := make h hpos M timeM bounded (fun F => (power F).1)
  refine ⟨fun F => Lax113256.LayoutThreshold.output P (R F), Lax113256.LayoutThreshold.writer P R timeR,?_⟩
  intro F
  let G := (R F).G
  let s := (M F).n^2
  let a := scale P G
  have hs : 0 < s := pow_pos (hpos.trans_le (power F).1) _
  have one : (1:ℝ) ≤ s := by exact_mod_cast hs
  have ha : 0 < a := by cases P <;> simp [a,scale]
  have haR : (0:ℝ) < a := by exact_mod_cast ha
  obtain ⟨hk,order,yes,no⟩ := output F
  have two : 2 ≤ G.n := htwo.trans ((Nat.le_mul_of_pos_right h hs).trans order)
  change (R F).k = C*s+1 at hk
  change (Satisfiable F → P.value G ≤ (a*((R F).k+1) : ℕ)) ∧
    (¬Satisfiable F → r*(a*((R F).k+1) : ℕ) < P.value G)
  rw [hk]
  push_cast
  constructor
  · intro sat
    have ub := bounds.upper G (C*s) (yes ((power F).2.1 ((base F).2.1 sat)))
    push_cast at ub
    change P.value G ≤ (a:ℝ)*_ at ub
    linarith
  · intro unsat
    have low := bounds.lower G (h*s) D two (Nat.mul_pos hpos hs) hD order (no ((power F).2.2 ((base F).2.2 unsat)))
    change ((h*s : ℕ):ℝ)*a ≤ 1000*D*(P.value G+a) at low
    push_cast at low
    have small : 1000*(D:ℝ)*(r*(C+2)+1) < h := by linarith
    have margin' := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right small (show (0:ℝ)<s by exact_mod_cast hs)) haR
    have pad : r*((C:ℝ)*s+2)+1 ≤ (r*(C+2)+1)*s := by nlinarith [mul_le_mul_of_nonneg_left one hr'.le]
    have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pad (show (0:ℝ) ≤ 1000*D by positivity)) haR.le
    have strong : (1000*(D:ℝ))*(r*((C:ℝ)*s+2)*a+a) < (1000*D)*(P.value G+a) := by
      nlinarith only [hp,margin',low]
    have := lt_of_mul_lt_mul_left strong (by positivity)
    linarith

end Lax113256Proofs.LayoutHardness
