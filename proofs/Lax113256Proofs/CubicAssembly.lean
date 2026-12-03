import Lax113256.CubicAssembly
import Lax113256.CubicWiring

namespace Lax113256Proofs.CubicAssembly

open Lax641446.GapReduction Lax113256.Hierarchies Lax113256.WidthInstances Lax113256.CubicWiring

/--
---
conclusion: Lax113256.CubicAssembly.construct
---
Wire the copies, lift the positive hierarchy, and round arbitrary cuts by majority.
The numbering of all vertices by a copy and a position gives the claimed graph order.
-/
theorem construct (c A : ℕ) (hc : 0 < c) (hA : 0 < A) (family : Lax113256.PortExpanders.Family c A)
    (h : ℕ) (hh : 0 < h) (M : Formula → Multigraph) (time : Polytime encodeFormula Multigraph.bits M)
    (bounded : Multigraph.BoundedEdges M) (size : ∀ F, h ≤ (M F).n) :
    ∃ R : Formula → Lax113256.WidthInstances.Instance, Polytime encodeFormula Instance.bits R ∧ ∀ F,
      let s := (M F).n ^ 2
      let C := 40002*(2+2*c)
      (R F).k = C*s+1 ∧
      (HasLoad (M F).multiplicity (40002*s) → HasLoad (unitWeight (R F).G) (C*s)) ∧
      ∃ ℓ : ℕ, s ≤ ℓ ∧ (R F).G.n = (M F).n*ℓ ∧
        ∀ S : Side (R F).G.n, ∃ (U : Side (M F).n) (j : ℕ),
          S.card ≤ U.card*ℓ+j ∧ U.card*ℓ ≤ S.card+j ∧
          j ≤ A * cut (R F).G S ∧ 2*boundary (M F).multiplicity U ≤ cut (R F).G S+j := by
  obtain ⟨W,machine⟩ := wire c A hc hA family h hh M time bounded size
  refine ⟨fun F => (W F).instanceOf,machine,fun F => ?_⟩
  have card := (Fintype.card_congr (W F).number).symm
  exact ⟨rfl,lifted (W F) (hh.trans_le (size F)),(W F).gadget.n,(W F).lower,
    by simpa only [Assembly.instanceOf,Fintype.card_prod,Fintype.card_fin] using card,rounded (W F)⟩

end Lax113256Proofs.CubicAssembly
