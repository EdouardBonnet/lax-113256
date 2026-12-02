import Lax113256Proofs.Carving
import Lax113256Proofs.CutMatchings
import Lax271696Proofs.CliqueExpr
import Mathlib.Tactic

namespace Lax113256Proofs.ExpressionCuts

open Lax113256.WidthInstances Lax113256.LayoutParameters Lax113256Proofs.Carving Lax113256Proofs.CutMatchings
open Lax271696Proofs.CliqueExpr
open scoped Classical

noncomputable section
variable {n k : ℕ}

private inductive Subexpr (e : Expr n k) : Expr n k → Prop
  | self : Subexpr e e
  | left {a : Expr n k} (b : Expr n k) : Subexpr e a → Subexpr e (.union a b)
  | right (a : Expr n k) {b : Expr n k} : Subexpr e b → Subexpr e (.union a b)
  | add {a : Expr n k} (i j : Fin k) : Subexpr e a → Subexpr e (.addEdges i j a)
  | relabel {a : Expr n k} (i j : Fin k) : Subexpr e a → Subexpr e (.relabel i j a)

private theorem sub_vertices {e r : Expr n k} (h : Subexpr e r) : verts e ⊆ verts r := by
  induction h with
  | self => exact Finset.Subset.rfl
  | left _ _ sub => exact sub.trans Finset.subset_union_left
  | right _ _ sub => exact sub.trans Finset.subset_union_right
  | add _ _ _ sub | relabel _ _ _ sub => exact sub

private theorem balanced_subexpr (hn : 2 ≤ n) (e : Expr n k) (large : n ≤ 3*(verts e).card) :
    ∃ a, Subexpr a e ∧ n ≤ 3*(verts a).card ∧ 3*(verts a).card ≤ 2*n := by
  induction e with
  | leaf v l =>
    exact ⟨_,Subexpr.self,large,by simp; omega⟩
  | union e f il ir =>
    by_cases small : 3*(verts (.union e f)).card ≤ 2*n
    · exact ⟨_,Subexpr.self,large,small⟩
    have total := Finset.card_union_le (verts e) (verts f)
    rw [verts_union] at small
    by_cases l : n ≤ 3*(verts e).card
    · obtain ⟨a,h,lo,hi⟩ := il l; exact ⟨a,h.left f,lo,hi⟩
    · obtain ⟨a,h,lo,hi⟩ := ir (by omega); exact ⟨a,h.right e,lo,hi⟩
  | addEdges i j e ih =>
    obtain ⟨a,h,lo,hi⟩ := ih large; exact ⟨a,h.add i j,lo,hi⟩
  | relabel i j e ih =>
    obtain ⟨a,h,lo,hi⟩ := ih large; exact ⟨a,h.relabel i j,lo,hi⟩

/-- Above a subexpression, equally labeled vertices keep identical adjacency to every vertex
outside the subexpression. They also occupy exactly the same classes at every ancestor. -/
private theorem propagate {a e : Expr n k} (h : Subexpr a e) (valid : Valid e) {u v : Fin n} {t : Fin k}
    (hu : u ∈ cls a t) (hv : v ∈ cls a t) :
    (∀ i, u ∈ cls e i ↔ v ∈ cls e i) ∧
      ∀ z ∉ verts a, (graph e).Adj u z ↔ (graph e).Adj v z := by
  have ua := cls_subset_verts a t hu
  have va := cls_subset_verts a t hv
  induction h with
  | self =>
    constructor
    · intro i
      exact ⟨fun m => (cls_unique a valid.nodup hu m) ▸ hv,
        fun m => (cls_unique a valid.nodup hv m) ▸ hu⟩
    · intro z hz
      exact iff_of_false (fun m => hz (mem_verts_of_adj _ m).2) (fun m => hz (mem_verts_of_adj _ m).2)
  | @left l r h ih =>
    obtain ⟨classes,edges⟩ := ih (Lax271696Proofs.CliqueExpr.Valid.left valid)
    have outside (x : Fin n) (hx : x ∈ verts a) : x ∉ verts r :=
      fun mem => Finset.disjoint_left.mp (Lax271696Proofs.CliqueExpr.Valid.disjoint valid) (sub_vertices h hx) mem
    constructor
    · intro i
      have nu := fun m => outside u ua (cls_subset_verts r i m)
      have nv := fun m => outside v va (cls_subset_verts r i m)
      simp only [cls_union,Finset.mem_union,classes i] <;> tauto
    · intro z hz
      have nu := fun m => outside u ua (mem_verts_of_adj r (v := z) m).1
      have nv := fun m => outside v va (mem_verts_of_adj r (v := z) m).1
      simp only [graph_union,SimpleGraph.sup_adj,edges z hz] <;> tauto
  | @right l r h ih =>
    obtain ⟨classes,edges⟩ := ih (Lax271696Proofs.CliqueExpr.Valid.right valid)
    have outside (x : Fin n) (hx : x ∈ verts a) : x ∉ verts l :=
      fun mem => Finset.disjoint_left.mp (Lax271696Proofs.CliqueExpr.Valid.disjoint valid) mem (sub_vertices h hx)
    constructor
    · intro i
      have nu := fun m => outside u ua (cls_subset_verts l i m)
      have nv := fun m => outside v va (cls_subset_verts l i m)
      simp only [cls_union,Finset.mem_union,classes i] <;> tauto
    · intro z hz
      have nu := fun m => outside u ua (mem_verts_of_adj l (v := z) m).1
      have nv := fun m => outside v va (mem_verts_of_adj l (v := z) m).1
      simp only [graph_union,SimpleGraph.sup_adj,edges z hz] <;> tauto
  | @add l i j h ih =>
    obtain ⟨classes,edges⟩ := ih (Lax271696Proofs.CliqueExpr.Valid.of_addEdges valid)
    refine ⟨classes,?_⟩
    intro z hz
    have uz : u ≠ z := fun eq => hz (eq ▸ ua)
    have vz : v ≠ z := fun eq => hz (eq ▸ va)
    simp [SimpleGraph.sup_adj,SimpleGraph.fromRel_adj,uz,vz,classes,edges z hz]
  | @relabel l i j h ih =>
    obtain ⟨classes,edges⟩ := ih (Lax271696Proofs.CliqueExpr.Valid.of_relabel valid)
    refine ⟨?_,edges⟩
    intro q
    by_cases b : q = j <;> by_cases c : q = i <;> by_cases eq : i = j <;> simp_all [classes]

theorem expression_lower (G : CubicGraph) {H D k : ℕ} (hn : 2 ≤ G.n) (expand : Expands G H D)
    {e : Expr G.n k} (valid : ValidFor e G.graph) : H ≤ 216*D*k := by
  obtain ⟨a,sub,lo,hi⟩ := balanced_subexpr hn e (by rw [valid.verts_eq,Finset.card_univ,Fintype.card_fin]; omega)
  obtain ⟨M,card,ind,_⟩ := whole_matching G (verts a)
  choose label tag using fun p : M => exists_mem_cls a (ind.sides p.val p.property).1
  have inj : Function.Injective label := by
    intro p q eq
    apply Subtype.ext
    apply (ind.induced p.val p.property q.val q.property).mp
    have clash := (propagate sub valid.toValid (tag p) (eq.symm ▸ tag q)).2 q.val.2 (ind.sides _ q.property).2
    rw [valid.graph_eq] at clash
    exact clash.mpr ((ind.induced _ q.property _ q.property).mpr rfl)
  have enough : M.card ≤ k := by simpa using Fintype.card_le_of_injective label inj
  have h := (balanced_boundary hn expand lo hi).trans (Nat.mul_le_mul_left _ (card.trans (Nat.mul_le_mul_left _ enough)))
  nlinarith only [h]

end
end Lax113256Proofs.ExpressionCuts
