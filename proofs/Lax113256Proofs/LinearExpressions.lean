import Lax113256Proofs.CutMatchings
import Lax113256Proofs.LayoutBounds
import Lax271696Proofs.CliqueExpr
import Mathlib.Tactic

namespace Lax113256Proofs.LinearExpressions

open Lax113256.Hierarchies Lax113256.WidthInstances Lax113256.LayoutParameters
open Lax113256Proofs.CutMatchings Lax271696Proofs.CliqueExpr
open scoped Classical
noncomputable section

private def live (G : CubicGraph) (S : Side G.n) := S.filter fun u => ∃ v ∉ S, G.graph.Adj u v

private theorem live_count (G : CubicGraph) (S : Side G.n) : (live G S).card ≤ cut G S := by
  have cover : live G S ⊆ (crossings G S).image Prod.fst := by
    intro u hu
    obtain ⟨left,v,right,adj⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_image.mpr ⟨(u,v),(mem_cross G S).mpr ⟨left,right,adj⟩,rfl⟩
  exact (Finset.card_le_card cover).trans (Finset.card_image_le.trans (crossings_card G S).le)

private structure Built (G : CubicGraph) (S : Side G.n) (b : ℕ) (e : Expr G.n (b+2)) : Prop where
  linear : Linear e
  valid : Valid e
  vertices : verts e = S
  edges : ∀ x y, (graph e).Adj x y ↔ x ∈ S ∧ y ∈ S ∧ G.graph.Adj x y
  private_label : ∀ x ∈ live G S, ∃ i : Fin (b+2), i ≠ 0 ∧ cls e i = {x}

private theorem join_neighbors {n k : ℕ} (e : Expr n k) (v : Fin n) (j : Fin k) (A : Finset (Fin n))
    (valid : Valid e) (linear : Linear e) (incoming : cls e j = {v})
    (tag : Fin n → Fin k) (labels : ∀ u ∈ A, tag u ≠ j ∧ cls e (tag u) = {u})
    (unused : v ∉ A) :
    ∃ r : Expr n k, Valid r ∧ Linear r ∧ verts r = verts e ∧ (∀ i, cls r i = cls e i) ∧
      ∀ x y, (graph r).Adj x y ↔ (graph e).Adj x y ∨ (x = v ∧ y ∈ A) ∨ (y = v ∧ x ∈ A) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨e,valid,linear,rfl,fun _ => rfl,by simp⟩
  | @insert u A fresh ih =>
    obtain ⟨r,vr,lr,vertices,classes,edge⟩ :=
      ih (fun w hw => labels w (Finset.mem_insert_of_mem hw)) (fun h => unused (Finset.mem_insert_of_mem h))
    obtain ⟨diff,slot⟩ := labels u (Finset.mem_insert_self ..)
    have uv : u ≠ v := fun eq => unused (eq ▸ Finset.mem_insert_self ..)
    refine ⟨.addEdges (tag u) j r,⟨vr.nodup,by simp [opsOk,vr.ops,diff]⟩,lr,vertices,classes,?_⟩
    intro x y
    simp only [graph_addEdges,SimpleGraph.sup_adj,SimpleGraph.fromRel_adj,classes,slot,incoming,
      Finset.mem_singleton,edge,Finset.mem_insert]
    by_cases xy : x = y
    · subst y; simp_all
    · tauto

private theorem first_vertex (G : CubicGraph) (b : ℕ) (v : Fin G.n) :
    ∃ e : Expr G.n (b+2), Built G {v} b e := by
  let j : Fin (b+2) := ⟨1,by omega⟩
  have nz : j ≠ 0 := by intro h; have eq := congrArg Fin.val h; simp [j] at eq
  refine ⟨.leaf v j,⟨trivial,⟨by simp,by simp⟩,rfl,?_,?_⟩⟩
  · intro x y
    simp only [graph_leaf,SimpleGraph.bot_adj,Finset.mem_singleton,false_iff,not_and]
    rintro rfl rfl
    exact G.graph.irrefl
  · intro x hx
    have eq : x = v := Finset.mem_singleton.mp (Finset.mem_filter.mp hx).1
    exact ⟨j,nz,by simp [eq]⟩

private theorem extend (G : CubicGraph) {b : ℕ} {S : Side G.n} {e : Expr G.n (b+2)}
    (old : Built G S b e) (small : cut G S ≤ b) (v : Fin G.n) (new : v ∉ S) :
    ∃ r : Expr G.n (b+2), Built G (insert v S) b r := by
  let active := live G S
  choose label ok using fun (x : active) => old.private_label x.val x.property
  let occupied := insert 0 (Finset.univ.image label)
  have space : occupied.card < Fintype.card (Fin (b+2)) := by
    have card := (Finset.card_insert_le (0 : Fin (b+2)) (Finset.univ.image label)).trans
      (Nat.add_le_add_right Finset.card_image_le 1)
    have sz := (live_count G S).trans small
    simpa [occupied,active] using card.trans_lt (by simp [active]; omega)
  have exists_free : ∃ j : Fin (b+2), j ∉ occupied := by
    by_contra! full
    have all : occupied = Finset.univ := Finset.eq_univ_of_forall full
    rw [all,Finset.card_univ] at space
    omega
  obtain ⟨j,free⟩ := exists_free
  have jnz : j ≠ 0 := fun eq => free (Finset.mem_insert.mpr (Or.inl eq))
  have used (x : active) : label x ≠ j := fun eq => free (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,eq⟩))
  let prepared := Expr.relabel j 0 e
  let start := Expr.union prepared (.leaf v j)
  have pv : verts prepared = S := old.vertices
  have nodup : (leafIds start).Nodup := by
    change (leafIds e ++ [v]).Nodup
    rw [List.nodup_append]
    refine ⟨old.valid.nodup,by simp,?_⟩
    intro x h y hy eq
    obtain rfl : y = v := by simpa using hy
    exact new (old.vertices ▸ (eq ▸ (mem_verts_iff e).mpr h))
  have valid : Valid start := ⟨nodup,by simp [start,prepared,old.valid.ops]⟩
  have linear : Linear start := ⟨old.linear,trivial,Or.inr rfl⟩
  have vertices : verts start = insert v S := by simp [start,prepared,old.vertices]
  have incoming : cls start j = {v} := by simp [start,prepared,jnz]
  have kept (x : active) : cls start (label x) = {x.val} := by
    simp [start,prepared,(ok x).1,used x,(ok x).2]
  let A := S.filter fun u => G.graph.Adj u v
  have active_mem {u : Fin G.n} (h : u ∈ A) : u ∈ active := by
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨h1,v,new,h2⟩
  let tag (u : Fin G.n) := if h : u ∈ active then label ⟨u,h⟩ else 0
  have slots (u : Fin G.n) (h : u ∈ A) : tag u ≠ j ∧ cls start (tag u) = {u} := by
    simpa [tag,active_mem h] using And.intro (used ⟨u,active_mem h⟩) (kept ⟨u,active_mem h⟩)
  obtain ⟨r,vr,lr,vs,cs,edges⟩ := join_neighbors start v j A valid linear incoming tag slots
    (fun h => new (Finset.mem_filter.mp h).1)
  refine ⟨r,⟨lr,vr,vs.trans vertices,?_,?_⟩⟩
  · intro x y
    rw [edges]
    simp only [start,prepared,graph_union,graph_leaf,graph_relabel,sup_bot_eq,old.edges,Finset.mem_insert,A,Finset.mem_filter]
    by_cases xv : x = v <;> by_cases yv : y = v
    · subst x; subst y; simp [new]
    · subst x; simp [new,yv,G.graph.adj_comm v y]
    · subst y; simp [new,xv]
    · simp [xv,yv]
  · intro x hx
    obtain ⟨xs,y,hy,adj⟩ := Finset.mem_filter.mp hx
    rcases Finset.mem_insert.mp xs with rfl|inside
    · exact ⟨j,jnz,(cs j).trans incoming⟩
    · have xx : x ∈ active := Finset.mem_filter.mpr ⟨inside,y,fun h => hy (Finset.mem_insert_of_mem h),adj⟩
      let a : active := ⟨x,xx⟩
      exact ⟨label a,(ok a).1,(cs _).trans (kept a)⟩

theorem linear_witness (G : CubicGraph) (b : ℕ) (low : HasLoad (unitWeight G) b) :
    G.n = 0 ∨ ∃ e : Expr G.n (b+2), Linear e ∧ ValidFor e G.graph := by
  by_cases zero : G.n = 0
  · exact Or.inl zero
  right
  obtain ⟨l,o,p⟩ := Lax113256Proofs.LayoutBounds.small_prefixes G b low
  have len : l.length = G.n := by simpa using o.length_eq
  have nd := o.nodup_iff.mpr (List.nodup_finRange _)
  have build (i : ℕ) (h : i < l.length) : ∃ e, Built G (l.take (i+1)).toFinset b e := by
    induction i with
    | zero =>
      cases l with
      | nil => simp at h
      | cons v l => simpa using first_vertex G b v
    | succ i ih =>
      obtain ⟨e,made⟩ := ih (by omega)
      have split := List.take_succ_eq_append_getElem (l := l) h
      have fresh : l[i+1] ∉ (l.take (i+1)).toFinset := by
        intro hx
        have bad : (l.take (i+2)).Nodup := nd.take
        rw [split,List.nodup_append] at bad
        exact bad.2.2 _ (List.mem_toFinset.mp hx) _ (List.mem_singleton_self _) rfl
      obtain ⟨r,yes⟩ := extend G made (p _) l[i+1] fresh
      refine ⟨r,?_⟩
      rw [split,List.toFinset_append]
      change Built G ((l.take (i+1)).toFinset ∪ {l[i+1]}) b r
      rwa [Finset.union_singleton]
  obtain ⟨e,h⟩ := build (l.length-1) (by omega)
  have covered : (l.take (l.length-1+1)).toFinset = Finset.univ := by
    have eq : l.length-1+1 = l.length := by omega
    rw [eq,List.take_length]
    ext x
    simp [o.mem_iff.mpr (List.mem_finRange x)]
  rw [covered] at h
  refine ⟨e,h.linear,⟨h.valid,h.vertices,?_⟩⟩
  apply SimpleGraph.ext
  funext x y
  exact propext (by simpa using h.edges x y)

end
end Lax113256Proofs.LinearExpressions
