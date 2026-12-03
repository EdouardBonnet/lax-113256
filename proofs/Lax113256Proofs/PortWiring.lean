import Lax113256Proofs.IncidenceSlots
import Lax113256Proofs.PortPairs

namespace Lax113256Proofs.PortWiring

open Lax113256.PortExpanders Lax113256.Hierarchies Lax113256.CubicWiring
open Lax113256Proofs.PortPairs Lax113256Proofs.IncidenceSlots
noncomputable section
open scoped Classical

variable {J : Gadget} (P : Pairs J) {n : ℕ}

def L (s : Fin n × Fin P.count) : Fin n × Fin J.n := (s.1,P.L s.2)
def R (s : Fin n × Fin P.count) : Fin n × Fin J.n := (s.1,P.R s.2)

private theorem Linj : Function.Injective (L P (n:=n)) :=
  fun _ _ e => Prod.ext (congrArg (fun a : Fin n × Fin J.n => a.1) e) (P.L.injective (congrArg Prod.snd e))
private theorem Rinj : Function.Injective (R P (n:=n)) :=
  fun _ _ e => Prod.ext (congrArg (fun a : Fin n × Fin J.n => a.1) e) (P.R.injective (congrArg Prod.snd e))
private theorem distinct (a b : Fin n × Fin P.count) : L P a ≠ R P b :=
  fun e => P.separate _ _ (congrArg Prod.snd e)

variable (f : Equiv.Perm (Fin n × Fin P.count))

def extra : SimpleGraph (Fin n × Fin J.n) where
  Adj x y := (∃ s, x=L P s ∧ y=R P (f s)) ∨ (∃ s, y=L P s ∧ x=R P (f s))
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨s,hl,hr⟩|⟨s,hl,hr⟩ <;> exact distinct P _ _ (hl.symm.trans hr)⟩

def within (J : Gadget) (n : ℕ) : SimpleGraph (Fin n × Fin J.n) where
  Adj x y := x.1 = y.1 ∧ J.graph.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

def graph : SimpleGraph (Fin n × Fin J.n) := within J n ⊔ extra P f

private theorem left_neighbors (s : Fin n × Fin P.count) :
    (extra P f).neighborSet (L P s) = {R P (f s)} := by
  ext v
  change ((∃ t, L P s=L P t ∧ v=R P (f t)) ∨ (∃ t, v=L P t ∧ L P s=R P (f t))) ↔ v = R P (f s)
  constructor
  · rintro (⟨t,e,h⟩|⟨t,_,e⟩)
    · exact (Linj P e) ▸ h
    · exact (distinct P _ _ e).elim
  · intro e; exact Or.inl ⟨s,rfl,e⟩

private theorem right_neighbors (s : Fin n × Fin P.count) :
    (extra P f).neighborSet (R P s) = {L P (f.symm s)} := by
  ext v
  change ((∃ t, R P s=L P t ∧ v=R P (f t)) ∨ (∃ t, v=L P t ∧ R P s=R P (f t))) ↔ v = L P (f.symm s)
  constructor
  · rintro (⟨t,e,_⟩|⟨t,h,e⟩)
    · exact (distinct P _ _ e.symm).elim
    · have eq := f.symm_apply_eq.mpr (Rinj P e)
      exact h.trans (congrArg (L P) eq.symm)
  · intro e; exact Or.inr ⟨f.symm s,e,by rw [Equiv.apply_symm_apply]⟩

private theorem nonport (x : Fin n × Fin J.n) (h : x.2 ∉ ports J) : (extra P f).neighborSet x = ∅ := by
  rw [P.covers] at h
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro y (⟨s,rfl,_⟩|⟨s,_,rfl⟩)
  · exact h (Or.inl ⟨_,rfl⟩)
  · exact h (Or.inr ⟨_,rfl⟩)

private theorem internal_degree (x : Fin n × Fin J.n) :
    ((within J n).neighborSet x).ncard = (J.graph.neighborSet x.2).ncard := by
  let e := Prod.mk x.1 (β := Fin J.n)
  have eq : (within J n).neighborSet x = e '' (J.graph.neighborSet x.2) := by
    ext y
    constructor
    · rintro ⟨h,edge⟩; exact ⟨y.2,edge,Prod.ext h rfl⟩
    · rintro ⟨z,edge,rfl⟩; exact ⟨rfl,edge⟩
  rw [eq,Set.ncard_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]

private theorem disjoint_neighbors (nofix : ∀ s, f s ≠ s) (x : Fin n × Fin J.n) :
    Disjoint ((within J n).neighborSet x) ((extra P f).neighborSet x) := by
  have fresh (s : Fin n × Fin P.count) : ¬(within J n).Adj (L P s) (R P (f s)) := by
    intro h
    exact nofix s (Prod.ext h.1.symm ((P.paired s.2 (f s).2).mp h.2).symm)
  apply Set.disjoint_left.mpr
  rintro y h (⟨s,rfl,rfl⟩|⟨s,rfl,rfl⟩)
  · exact fresh _ h
  · exact fresh _ h.symm

theorem cubic (degrees : ∀ v, (J.graph.neighborSet v).ncard=2 ∨ (J.graph.neighborSet v).ncard=3)
    (nofix : ∀ s, f s ≠ s) (x : Fin n × Fin J.n) : ((graph P f).neighborSet x).ncard = 3 := by
  change (((within J n).neighborSet x) ∪ (extra P f).neighborSet x).ncard = 3
  rw [Set.ncard_union_eq (disjoint_neighbors P f nofix x),internal_degree]
  by_cases hp : x.2 ∈ ports J
  · have d : (J.graph.neighborSet x.2).ncard = 2 := hp
    rw [d]
    rw [P.covers] at hp
    rcases hp with ⟨r,hr⟩|⟨r,hr⟩
    · have eq : x = L P (x.1,r) := Prod.ext rfl hr.symm
      rw [eq,left_neighbors,Set.ncard_singleton]
    · have eq : x = R P (x.1,r) := Prod.ext rfl hr.symm
      rw [eq,right_neighbors,Set.ncard_singleton]
  · rw [(degrees _).resolve_left hp,nonport P f x hp,Set.ncard_empty,Nat.add_zero]

theorem bipartite : (graph P f).IsBipartite := by
  refine ⟨fun x => P.coloring x.2,?_⟩
  rintro x y (h|⟨s,rfl,rfl⟩|⟨s,rfl,rfl⟩)
  · exact P.coloring.valid h.2
  · change P.coloring (P.L _) ≠ P.coloring (P.R _); rw [P.left_zero,P.right_one]; decide
  · change P.coloring (P.R _) ≠ P.coloring (P.L _); rw [P.left_zero,P.right_one]; decide

theorem matching {x y z : Fin n × Fin J.n}
    (h : (graph P f).Adj x y) (k : (graph P f).Adj x z) (hy : x.1 ≠ y.1) (hz : x.1 ≠ z.1) : y=z := by
  obtain h|h := h
  · exact (hy h.1).elim
  obtain k|k := k
  · exact (hz k.1).elim
  change z ∈ (extra P f).neighborSet x at k
  rcases h with ⟨s,rfl,rfl⟩|⟨s,rfl,rfl⟩
  · rw [left_neighbors] at k; exact k.symm
  · rw [right_neighbors,Equiv.symm_apply_apply] at k; exact k.symm

variable {M : Multigraph} (two : ∀ i, incidence M i + 2 ≤ P.count)

theorem crossing_count (i j : Fin M.n) (ne : i ≠ j) :
    ({p : Fin J.n × Fin J.n | (graph P (routing M P.count two)).Adj (i,p.1) (j,p.2)} : Set _).ncard =
      2*M.multiplicity i j := by
  let f := routing M P.count two
  let source (i j : Fin M.n) := {r : Fin P.count | (f (i,r)).1=j}
  let send (r : Fin P.count) := (P.L r,P.R (f (i,r)).2)
  let recv (r : Fin P.count) := (P.R (f (j,r)).2,P.L r)
  have edges : {p : Fin J.n × Fin J.n | (graph P f).Adj (i,p.1) (j,p.2)} =
      send '' source i j ∪ recv '' source j i := by
    ext p
    constructor
    · rintro (same|⟨⟨k,r⟩,hl,hr⟩|⟨⟨k,r⟩,hl,hr⟩)
      · exact (ne same.1).elim
      · obtain rfl : i=k := congrArg Prod.fst hl
        exact Or.inl ⟨r,(congrArg Prod.fst hr).symm,Prod.ext (congrArg Prod.snd hl).symm (congrArg Prod.snd hr).symm⟩
      · obtain rfl : j=k := congrArg Prod.fst hl
        exact Or.inr ⟨r,(congrArg Prod.fst hr).symm,Prod.ext (congrArg Prod.snd hr).symm (congrArg Prod.snd hl).symm⟩
    · rintro (⟨r,hr,rfl⟩|⟨r,hr,rfl⟩)
      · exact Or.inr (Or.inl ⟨(i,r),rfl,Prod.ext hr.symm rfl⟩)
      · exact Or.inr (Or.inr ⟨(j,r),rfl,Prod.ext hr.symm rfl⟩)
  have dis : Disjoint (send '' source i j) (recv '' source j i) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨r,_,rfl⟩ ⟨s,_,eq⟩
    exact P.separate _ _ (congrArg Prod.fst eq).symm
  have sinj : Function.Injective send := fun _ _ h => P.L.injective (congrArg Prod.fst h)
  have rinj : Function.Injective recv := fun _ _ h => P.L.injective (congrArg Prod.snd h)
  change ({p : Fin J.n × Fin J.n | (graph P f).Adj (i,p.1) (j,p.2)} : Set _).ncard = _
  rw [edges,Set.ncard_union_eq dis,Set.ncard_image_of_injective _ sinj,Set.ncard_image_of_injective _ rinj]
  change ({r : Fin P.count | (routing M P.count two (i,r)).1=j} : Set _).ncard +
    ({r : Fin P.count | (routing M P.count two (j,r)).1=i} : Set _).ncard = _
  rw [routed_count _ _ _ i j ne,routed_count _ _ _ j i ne.symm,M.symmetric j i,two_mul]

/-- The same numbering of the product is used by the bit matrix and by all cut counts. -/
def assemble (M : Multigraph) {c A : ℕ} (enough : request M + 2 ≤ P.count) (size : J.n ≤ c*request M)
    (degrees : ∀ v, (J.graph.neighborSet v).ncard=2 ∨ (J.graph.neighborSet v).ncard=3)
    (expands : ∀ S : Set (Fin J.n), min S.ncard Sᶜ.ncard ≤ A*(Lax920634.EdgeExpansion.edgeBoundary J.graph S).ncard) :
    Assembly M c A := by
  have fits (i : Fin M.n) : incidence M i + 2 ≤ P.count := by
    have h : incidence M i ≤ Finset.univ.sup (incidence M) := Finset.le_sup (Finset.mem_univ i)
    exact (Nat.add_le_add_right (h.trans (le_max_right _ _)) 2).trans enough
  let f := routing M P.count fits
  let G := graph P f
  let e : Fin M.n × Fin J.n ≃ Fin (M.n*J.n) := finProdFinEquiv
  let numbered : Lax113256.WidthInstances.CubicGraph := {
    n := M.n*J.n
    graph := G.comap e.symm
    cubic x := by
      change (e.symm ⁻¹' G.neighborSet (e.symm x)).ncard = 3
      rw [Set.ncard_preimage_of_injective_subset_range e.symm.injective (by simp [e.symm.surjective.range_eq])]
      exact cubic P f degrees (deranges M P.count fits) _
    bipartite := ⟨fun x => (bipartite P f).some (e.symm x),fun {_ _} h => (bipartite P f).some.valid h⟩ }
  have total := P.number_ports
  have cap := (ports J).ncard_le_card
  rw [Nat.card_fin] at cap
  have base : M.n^2 ≤ request M := le_max_left _ _
  refine { output := numbered, gadget := J, number := e, lower := by omega, upper := size, expands := expands,
           internal := ?_, external_matching := ?_, count := ?_ }
  · intro i a b h
    change G.Adj (e.symm (e _)) (e.symm (e _))
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact Or.inl ⟨rfl,h⟩
  · intro p q r h k hq hr
    change G.Adj (e.symm (e p)) (e.symm (e q)) at h
    change G.Adj (e.symm (e p)) (e.symm (e r)) at k
    simp only [Equiv.symm_apply_apply] at h k
    exact matching P f h k hq hr
  · intro i j ne
    change ({p : Fin J.n × Fin J.n | G.Adj (e.symm (e (i,p.1))) (e.symm (e (j,p.2)))} : Set _).ncard = _
    simp only [Equiv.symm_apply_apply]
    exact crossing_count P fits i j ne

/--
---
conclusion: Lax113256.CubicWiring.exists_assembly
---
Each occupied slot sends its left endpoint to the right endpoint of the reversed
multigraph incidence. The unused suffix is cycled within its copy. The new edges
form a matching disjoint from the gadget edges, and come in two orientations for
each original edge. Relabel the product to obtain the numbered cubic bipartite graph.
-/
theorem exists_assembly (M : Multigraph) (positive : 0 < M.n) {c A : ℕ} (family : Family c A) :
    Nonempty (Assembly M c A) := by
  obtain ⟨F,_,spec⟩ := family
  have pos : 0 < request M := (pow_pos positive 2).trans_le (le_max_left _ _)
  obtain ⟨size,color,deg,pairs,many,exp⟩ := spec (request M) pos
  let P := ofColor _ color.some pairs
  have card := P.number_ports
  exact ⟨assemble P M (by omega) size deg exp⟩

end
end Lax113256Proofs.PortWiring
