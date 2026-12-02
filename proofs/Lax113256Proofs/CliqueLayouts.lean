import Lax113256Proofs.LinearExpressions
import Lax113256Proofs.ExpressionCuts
import Lax113256Proofs.WeightedHierarchy
import Lax113256.LayoutBounds

namespace Lax113256Proofs.CliqueLayouts

open Lax113256.Hierarchies Lax113256.WidthInstances Lax113256.LayoutParameters Lax113256.LayoutBounds
open Lax113256Proofs.LinearExpressions Lax113256Proofs.ExpressionCuts Lax825442.CliqueWidth
open Lax271696Proofs.CliqueExpr
open scoped Classical

noncomputable section
variable {n m k : ℕ}

private def rename (p : Fin n ≃ Fin m) : Expr n k → Expr m k
  | .leaf x i => .leaf (p x) i
  | .union l r => .union (rename p l) (rename p r)
  | .addEdges i j e => .addEdges i j (rename p e)
  | .relabel i j e => .relabel i j (rename p e)

private theorem renamed_leaves (p : Fin n ≃ Fin m) (e : Expr n k) :
    leafIds (rename p e) = (leafIds e).map p := by induction e <;> simp_all [rename]

private theorem renamed_class (p : Fin n ≃ Fin m) (e : Expr n k) (i : Fin k) (v : Fin n) :
    p v ∈ cls (rename p e) i ↔ v ∈ cls e i := by
  induction e generalizing i with
  | leaf x j => by_cases h : i = j <;> simp [rename,h]
  | union l r il ir => simp [rename,il,ir]
  | addEdges j t e ih => simp [rename,ih]
  | relabel j t e ih =>
    by_cases h : i = t <;> by_cases h' : i = j <;> by_cases same : j = t <;> simp_all [rename]

private theorem renamed_adj (p : Fin n ≃ Fin m) (e : Expr n k) (u v : Fin n) :
    (graph (rename p e)).Adj (p u) (p v) ↔ (graph e).Adj u v := by
  induction e with
  | leaf x j => simp [rename]
  | union l r il ir => simp [rename,SimpleGraph.sup_adj,il,ir]
  | addEdges i j e ih => simp [rename,SimpleGraph.sup_adj,SimpleGraph.fromRel_adj,ih,renamed_class,p.injective.ne_iff]
  | relabel i j e ih => simp [rename,ih]

private theorem renamed_valid (p : Fin n ≃ Fin m) {e : Expr n k} {G : SimpleGraph (Fin n)}
    (h : ValidFor e G) : ValidFor (rename p e) (G.comap p.symm) := by
  have ops (r : Expr n k) : opsOk (rename p r) = opsOk r := by induction r <;> simp_all [rename]
  refine ⟨⟨by rw [renamed_leaves]; exact h.nodup.map p.injective,by rw [ops,h.ops]⟩,?_,?_⟩
  · apply Finset.eq_univ_of_forall
    intro v
    obtain ⟨u,rfl⟩ := p.surjective v
    rw [mem_verts_iff,renamed_leaves,List.mem_map]
    exact ⟨u,(mem_verts_iff _).mp (h.verts_eq ▸ Finset.mem_univ _),rfl⟩
  · apply SimpleGraph.ext
    funext x y
    obtain ⟨u,rfl⟩ := p.surjective x
    obtain ⟨v,rfl⟩ := p.surjective y
    exact propext (by simpa [SimpleGraph.comap,← h.graph_eq] using renamed_adj p e u v)

private theorem numbered (G : CubicGraph) (k : ℕ) : HasCliqueWidthAtMost G.graph k ↔
    G.n = 0 ∨ ∃ e : Expr G.n k, ValidFor e G.graph := by
  let p := Fintype.equivFin (Fin G.n)
  constructor
  · rintro (hn|⟨e,valid⟩)
    · exact Or.inl (by simpa using hn)
    · refine Or.inr ⟨rename p.symm e,?_⟩
      have r := renamed_valid p.symm valid
      have same : (G.graph.comap p.symm).comap p = G.graph := by
        apply SimpleGraph.ext
        funext x y
        simp [SimpleGraph.comap]
      exact same ▸ r
  · rintro (hn|⟨e,valid⟩)
    · exact Or.inl (by simpa using hn)
    · exact Or.inr ⟨rename p e,renamed_valid p valid⟩

private def best (G : CubicGraph) (linear : Bool) : ℕ :=
  if linear then linearCliqueWidth G else cliqueWidth G.graph

private theorem clique_upper (G : CubicGraph) (b : ℕ) (linear : Bool) (low : HasLoad (unitWeight G) b) :
    best G linear ≤ b+2 := by
  have give := linear_witness G b low
  cases linear with
  | true => exact Nat.sInf_le give
  | false =>
    apply Nat.sInf_le
    apply (numbered G _).mpr
    rcases give with zero|⟨e,_,valid⟩
    · exact Or.inl zero
    · exact Or.inr ⟨e,valid⟩

private theorem clique_lower (G : CubicGraph) {H D : ℕ} (hn : 2 ≤ G.n) (expand : Expands G H D)
    (linear : Bool) : H ≤ 216*D*best G linear := by
  obtain ⟨t,vt,_⟩ := Lax113256Proofs.WeightedHierarchy.terminal_tree (fun _ _ : Fin G.n => (0 : ℚ))
    (fun _ _ => le_rfl) (fun _ _ => rfl) Finset.univ ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  obtain (zero|⟨e,le,ve⟩) := linear_witness G (load (unitWeight G) t) ⟨t,vt,le_rfl⟩
  · omega
  cases linear with
  | true =>
    have setNonempty : {k : ℕ | G.n = 0 ∨ ∃ e : Expr G.n k, Linear e ∧ ValidFor e G.graph}.Nonempty :=
      ⟨_,Or.inr ⟨e,le,ve⟩⟩
    obtain (zero|⟨r,_,valid⟩) := Nat.sInf_mem setNonempty
    · omega
    · exact expression_lower G hn expand valid
  | false =>
    have setNonempty : {k : ℕ | HasCliqueWidthAtMost G.graph k}.Nonempty := ⟨_,(numbered G _).mpr (Or.inr ⟨e,ve⟩)⟩
    obtain (zero|⟨r,valid⟩) := (numbered G _).mp (Nat.sInf_mem setNonempty)
    · omega
    · exact expression_lower G hn expand valid

private theorem estimates (P : Parameter) (linear : Bool) (sc : ∀ G, scale P G = 1)
    (val : ∀ G, P.value G = (best G linear : ℝ)) : Estimates P := by
  constructor
  · intro G b low
    rw [val,sc]
    simp only [Nat.cast_one,one_mul]
    exact_mod_cast clique_upper G b linear low
  · intro G H D hn _ _ _ expand
    have h := clique_lower G hn expand linear
    rw [val,sc]
    simp only [Nat.cast_one,mul_one]
    exact_mod_cast (show H ≤ 1000*D*(best G linear+1) by
      nlinarith only [h,Nat.zero_le D,Nat.zero_le (D*best G linear)])

/--
---
conclusion: Lax113256.LayoutBounds.label_widths
---
A low-cutwidth order gives a linear expression with one private label per active vertex,
one label for the incoming vertex, and one for finished vertices. For the reverse bound,
equally labeled vertices in a subexpression have identical neighborhoods outside it.
The endpoints of an induced matching across a balanced subexpression need distinct labels.
-/
theorem label_widths : Estimates .cliqueWidth ∧ Estimates .linearCliqueWidth :=
  ⟨estimates _ false (fun _ => rfl) (fun _ => rfl),estimates _ true (fun _ => rfl) (fun _ => rfl)⟩

end
end Lax113256Proofs.CliqueLayouts
