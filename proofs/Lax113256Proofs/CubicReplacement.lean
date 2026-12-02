import Lax113256.CubicAssembly
import Mathlib.Tactic

namespace Lax113256Proofs.CubicReplacement

open Lax641446.GapReduction Lax113256.Hierarchies Lax113256.WidthInstances
open Lax113256.CubicAssembly

private theorem demand_round {N a b j : ℕ} (ha : a ≤ N) (hb : b ≤ N)
    (hab : a ≤ b+j) (hba : b ≤ a+j) :
    a*(N-a) ≤ b*(N-b)+j*N := by
  have lo : |(a:ℤ)-b| ≤ j := by
    rw [abs_le]; omega
  have hi : |(N:ℤ)-a-b| ≤ N := by rw [abs_le]; omega
  have bound := (le_abs_self (((a:ℤ)-b)*(N-a-b))).trans
    ((abs_mul _ _).le.trans (mul_le_mul lo hi (abs_nonneg _) (by positivity)))
  have z : (a:ℤ)*(N-a) ≤ b*(N-b)+j*N := by linarith only [bound]
  exact_mod_cast (by simpa only [Int.natCast_sub ha, Int.natCast_sub hb] using z :
    (a:ℤ)*((N-a : ℕ):ℤ) ≤ b*((N-b : ℕ):ℤ)+j*N)

private theorem rounded_bound {n ℓ h a u j t e A : ℕ}
    (ha : a ≤ n*ℓ) (hu : u ≤ n) (size : h*n^2 ≤ n*ℓ)
    (left : a ≤ u*ℓ+j) (right : u*ℓ ≤ a+j)
    (moves : j ≤ A*t) (betweenCopies : 2*e ≤ t+j)
    (expansion : h*u*(n-u) ≤ e) :
    h*n^2*a*(n*ℓ-a) ≤ (1+2*A)*(n*ℓ)^2*t := by
  have rounded := demand_round ha (Nat.mul_le_mul_right ℓ hu) left right
  have whole : h*n^2*(u*ℓ*(n*ℓ-u*ℓ)) ≤ e*(n*ℓ)^2 := by
    rw [← Nat.sub_mul]
    calc
      _ = (h*u*(n-u))*(n*ℓ)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ expansion
  have extra : h*n^2*(j*(n*ℓ)) ≤ j*(n*ℓ)^2 := by
    calc
      _ ≤ (n*ℓ)*(j*(n*ℓ)) := Nat.mul_le_mul_right _ size
      _ = _ := by ring
  have et : e+j ≤ (1+2*A)*t := by nlinarith only [betweenCopies,moves,Nat.zero_le e]
  calc
    _ = h*n^2*(a*(n*ℓ-a)) := by ring
    _ ≤ h*n^2*(u*ℓ*(n*ℓ-u*ℓ)+j*(n*ℓ)) := Nat.mul_le_mul_left _ rounded
    _ = _ := Nat.mul_add _ _ _
    _ ≤ e*(n*ℓ)^2+j*(n*ℓ)^2 := Nat.add_le_add whole extra
    _ = (e+j)*(n*ℓ)^2 := by ring
    _ ≤ ((1+2*A)*t)*(n*ℓ)^2 := Nat.mul_le_mul_right _ et
    _ = _ := by ring

/--
---
conclusion: Lax113256.CubicReplacement.replacement
---
Use equal-sized vertex gadgets. Each moved vertex changes at most $N$ separated pairs, where $N$ is the output order, and $hs\le N$. The uniform expansion bound of the multigraph therefore survives rounding with coefficient $1/(1+2A)$.
-/
theorem replacement : ∃ C D : ℕ, 0 < C ∧ 0 < D ∧ ∀ (h : ℕ), 0 < h →
    ∀ M : Formula → Multigraph, Polytime encodeFormula Multigraph.bits M →
    Multigraph.BoundedEdges M → (∀ F, h ≤ (M F).n) →
    ∃ R : Formula → Lax113256.WidthInstances.Instance, Polytime encodeFormula Instance.bits R ∧ ∀ F,
      let s := (M F).n ^ 2
      (R F).k = C*s + 1 ∧ h*s ≤ (R F).G.n ∧
      (HasLoad (M F).multiplicity (40002*s) → HasLoad (unitWeight (R F).G) (C*s)) ∧
      (Lax113256.CartesianPower.Expands h (M F) → Expands (R F).G (h*s) D) := by
  obtain ⟨c,A,hc,hA,ports⟩ := Lax113256.PortExpanders.family
  refine ⟨40002*(2+2*c),1+2*A,by positivity,by positivity,?_⟩
  intro h hh M time bounded size
  obtain ⟨R,poly,build⟩ := construct c A hc hA ports h hh M time bounded size
  refine ⟨R,poly,?_⟩
  intro F
  obtain ⟨hk,yes,ℓ,hℓ,order,cuts⟩ := build F
  have enough := Nat.mul_le_mul (size F) hℓ
  refine ⟨hk,order ▸ enough,yes,?_⟩
  intro neg S
  obtain ⟨U,j,lo,hi,moves,crossings⟩ := cuts S
  have ha : S.card ≤ (M F).n*ℓ := by simpa [← order] using S.card_le_univ
  have hu : U.card ≤ (M F).n := by simpa using U.card_le_univ
  have bound := rounded_bound ha hu enough lo hi moves crossings (neg U)
  simpa only [← order] using bound

end Lax113256Proofs.CubicReplacement
