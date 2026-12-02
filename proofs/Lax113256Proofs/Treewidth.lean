import Lax113256.WidthBounds
import Lax920634.ExpansionTreewidth
import Mathlib.Tactic

namespace Lax113256Proofs.Treewidth

open Lax113256.WidthInstances Lax228581.Treewidth Lax920634.EdgeExpansion

/--
---
conclusion: Lax113256.WidthBounds.tree_bound
---
A cut on the smaller side separates at least half the order times its size in pairs. Apply the registered subcubic expansion bound with $d=\lfloor Dn/H\rfloor+1$, and absorb the integer rounding using $H\le n$.
-/
theorem tree_bound (G : CubicGraph) (H D : ℕ) (hH : 0 < H) (hD : 0 < D)
    (size : H ≤ G.n) (expand : Expands G H D) : H ≤ 49 * D * (treewidth G.graph + 1) := by
  classical
  let d := D*G.n / H + 1
  have hd : 0 < d := Nat.zero_lt_succ _
  have hfloor : D * G.n < d * H := by simpa only [d, Nat.mul_comm H] using Nat.lt_mul_div_succ (D*G.n) hH
  have hn : 0 < G.n := hH.trans_le size
  have hex : HasEdgeExpansionAtLeast G.graph (1/(8*(d:ℚ))) := by
    intro S small
    rw [Fintype.card_fin] at small
    let U : Finset (Fin G.n) := S.toFinset
    have card : U.card = S.ncard := (Set.ncard_eq_toFinset_card' S).symm
    have hc : cut G U = (edgeBoundary G.graph S).ncard := by simp [cut,U]
    have hb := expand U
    rw [hc,card] at hb
    let t := (edgeBoundary G.graph S).ncard
    change _ ≤ D * G.n^2 * t at hb
    have complement : G.n ≤ 2*(G.n - S.ncard) := by omega
    have h₁ : H*S.ncard*G.n ≤ 2*(D*G.n^2*t) := calc
      _ ≤ H*S.ncard*(2*(G.n-S.ncard)) := Nat.mul_le_mul_left _ complement
      _ = 2*(H*S.ncard*(G.n-S.ncard)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 hb
    have h₂ : H*S.ncard ≤ 2*(D*G.n)*t := by
      apply Nat.le_of_mul_le_mul_right _ hn
      calc
        _ ≤ _ := h₁
        _ = _ := by ring
    have h₃ : S.ncard ≤ 8*d*t := by
      apply Nat.le_of_mul_le_mul_right _ hH
      calc
        S.ncard*H = H*S.ncard := by ac_rfl
        _ ≤ _ := h₂
        _ ≤ 2*(d*H)*t := by gcongr
        _ ≤ (8*d*t)*H := by nlinarith
    change 1 / (8*(d:ℚ)) * (S.ncard:ℚ) ≤ (t:ℚ)
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    exact_mod_cast (by simpa [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using h₃ : S.ncard ≤ t*(8*d))
  have subcubic : IsSubcubic G.graph := fun v => (G.cubic v).le
  have order := Lax920634.ExpansionTreewidth.order_le_treewidth G.graph d hd subcubic hex
  have Hn : H ≤ D*G.n := size.trans (Nat.le_mul_of_pos_left _ hD)
  have hd' : d*H ≤ 2*(D*G.n) := by
    dsimp [d]
    rw [Nat.add_mul, one_mul]
    have floor := Nat.div_mul_le_self (D*G.n) H
    omega
  have coeff : (24*d+1)*H ≤ 49*(D*G.n) := by nlinarith only [hd',Hn]
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    H * G.n ≤ H*((24*d+1)*(treewidth G.graph+1)) := Nat.mul_le_mul_left _ order
    _ = ((24*d+1)*H)*(treewidth G.graph+1) := by ring
    _ ≤ (49*(D*G.n))*(treewidth G.graph+1) := Nat.mul_le_mul_right _ coeff
    _ = _ := by ring

end Lax113256Proofs.Treewidth
