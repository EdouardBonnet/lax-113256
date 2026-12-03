import Lax113256.PortExpanders
import Lax920634Proofs.Paths

namespace Lax113256Proofs.PortCycles

open Lax113256.PortExpanders Lax920634.EdgeExpansion Lax920634.PathReplacement Lax920634Proofs.Paths
open scoped Classical

variable {n : ℕ}

abbrev Cloud (n : ℕ) := Fin n × Fin 8

def mirror : Fin 8 → Fin 8 := ![0,1,5,6,7,2,3,4]

def channel : Fin 8 → Fin 3 := ![0,0,0,2,1,0,2,1]

def left (a : Fin 8) := a.val%2 = 0

def reserved (a : Fin 8) := a.val < 2

instance (a : Fin 8) : Decidable (left a) := inferInstanceAs (Decidable (_ % 2 = 0))
instance (a : Fin 8) : Decidable (reserved a) := inferInstanceAs (Decidable (_ < 2))

private theorem mirror_twice : ∀ a, mirror (mirror a) = a := by decide
private theorem mirror_channel : ∀ a, channel (mirror a) = channel a := by decide
private theorem mirror_side : ∀ a, ¬ reserved a → (left (mirror a) ↔ ¬ left a) := by decide
private theorem mirror_active : ∀ a, reserved (mirror a) ↔ reserved a := by decide
private theorem mirror_distinct : ∀ a, ¬ reserved a → mirror a ≠ a ∧ mirror a ≠ a+1 ∧ mirror a ≠ a-1 := by decide

def mate (P : Fin 3 → Equiv.Perm (Fin n)) (u : Cloud n) : Cloud n :=
  if reserved u.2 then u
  else (if left u.2 then P (channel u.2) u.1 else (P (channel u.2)).symm u.1,mirror u.2)

theorem mate_involutive (P : Fin 3 → Equiv.Perm (Fin n)) : Function.Involutive (mate P) := by
  rintro ⟨u,a⟩
  by_cases idle : reserved a
  · simp [mate,idle]
  have next := (mirror_active a).not.mpr idle
  by_cases h : left a <;> simp [mate,idle,h,next,mirror_side a idle,mirror_twice,mirror_channel]

def next (u : Cloud n) : Cloud n := (u.1,u.2+1)
def prev (u : Cloud n) : Cloud n := (u.1,u.2-1)

private theorem cycle_facts : ∀ i : Fin 8, i+1 ≠ i ∧ i-1 ≠ i ∧ i+1 ≠ i-1 ∧ (i+1)-1 = i ∧ (i-1)+1 = i := by decide

def network (P : Fin 3 → Equiv.Perm (Fin n)) : SimpleGraph (Cloud n) where
  Adj u v := v = next u ∨ v = prev u ∨ (¬reserved u.2 ∧ v = mate P u)
  symm := by
    constructor
    intro u v h
    rcases h with rfl|rfl|⟨h,rfl⟩
    · exact Or.inr (Or.inl (Prod.ext rfl (cycle_facts u.2).2.2.2.1.symm))
    · exact Or.inl (Prod.ext rfl (cycle_facts u.2).2.2.2.2.symm)
    · exact Or.inr (Or.inr ⟨by simpa only [mate,if_neg h,mirror_active] using h,(mate_involutive P u).symm⟩)
  loopless := by
    constructor
    intro u h
    rcases h with h|h|⟨active,h⟩
    · exact (cycle_facts u.2).1 (congrArg Prod.snd h).symm
    · exact (cycle_facts u.2).2.1 (congrArg Prod.snd h).symm
    · exact (mirror_distinct _ active).1 (by simpa [mate,active] using (congrArg Prod.snd h).symm)

theorem degree (P : Fin 3 → Equiv.Perm (Fin n)) (u : Cloud n) :
    ((network P).neighborSet u).ncard = if reserved u.2 then 2 else 3 := by
  classical
  have different : next u ≠ prev u := fun h => (cycle_facts u.2).2.2.1 (congrArg Prod.snd h)
  by_cases r : reserved u.2
  · have eq : (network P).neighborSet u = {next u,prev u} := by ext v; simp [network,SimpleGraph.mem_neighborSet,r]
    simp [eq,r,different]
  · have third1 : next u ≠ mate P u := by
      intro h; exact (mirror_distinct _ r).2.1 (by simpa [next,mate,r] using (congrArg Prod.snd h).symm)
    have third2 : prev u ≠ mate P u := by
      intro h; exact (mirror_distinct _ r).2.2 (by simpa [prev,mate,r] using (congrArg Prod.snd h).symm)
    have eq : (network P).neighborSet u = {next u,prev u,mate P u} := by ext v; simp [network,SimpleGraph.mem_neighborSet,r]
    simp [eq,r,different,third1,third2]

def sites : Set (Cloud n) := {u | reserved u.2}

theorem site_degree (P : Fin 3 → Equiv.Perm (Fin n)) (u : Cloud n) (r : u ∈ sites) :
    ((network P).neighborSet u ∩ sites).ncard = 1 := by
  have sides : ∀ a : Fin 8, reserved a → (reserved (a+1) ↔ ¬reserved (a-1)) := by decide
  have r' : reserved u.2 := r
  by_cases h : reserved (u.2+1)
  · have no := (sides _ r').mp h
    have eq : (network P).neighborSet u ∩ sites = {next u} := by
      ext v
      change ((_ ∨ _ ∨ _) ∧ reserved v.2) ↔ v = next u
      constructor
      · rintro ⟨he,hs⟩
        rcases he with h|rfl|⟨hn,_⟩
        · exact h
        · exact (no hs).elim
        · exact (hn r').elim
      · rintro rfl; exact ⟨Or.inl rfl,h⟩
    simp [eq]
  · have yes : reserved (u.2-1) := by have := sides _ r'; tauto
    have eq : (network P).neighborSet u ∩ sites = {prev u} := by
      ext v
      change ((_ ∨ _ ∨ _) ∧ reserved v.2) ↔ v = prev u
      constructor
      · rintro ⟨he,hs⟩
        rcases he with rfl|h|⟨hn,_⟩
        · exact (h hs).elim
        · exact h
        · exact (hn r').elim
      · rintro rfl; exact ⟨Or.inr (Or.inl rfl),yes⟩
    simp [eq]

theorem sites_card : (sites (n := n)).ncard = 2*n := by
  have eq : sites (n := n) = (Set.univ : Set (Fin n)) ×ˢ ({0,1} : Set (Fin 8)) := by
    ext u
    simp only [sites,Set.mem_ofPred_eq,Set.mem_prod,Set.mem_univ,true_and,Set.mem_insert_iff,Set.mem_singleton_iff]
    exact (show ∀ a : Fin 8, reserved a ↔ a = 0 ∨ a = 1 by decide) u.2
  simp [eq,Set.ncard_prod,Nat.mul_comm]

theorem bipartite (P : Fin 3 → Equiv.Perm (Fin n)) : (network P).IsBipartite := by
  let color (a : Fin 8) : Fin 2 := ⟨a.val%2,Nat.mod_lt _ (by decide)⟩
  have c : ∀ a : Fin 8, color a ≠ color (a+1) ∧ color a ≠ color (a-1) ∧
      (¬reserved a → color a ≠ color (mirror a)) := by decide
  refine ⟨fun u => color u.2,?_⟩
  rintro u v (rfl|rfl|⟨h,rfl⟩)
  · exact (c _).1
  · exact (c _).2.1
  · simpa [mate,h] using (c _).2.2 h

theorem contains_path (P : Fin 3 → Equiv.Perm (Fin n)) : graph (mate P) ≤ network P := by
  have step : ∀ a b : Fin 8, a.val+1=b.val → b=a+1 := by decide
  have give {u v : Cloud n} (hne : u ≠ v) (h : (u.1=v.1 ∧ u.2.val+1=v.2.val) ∨ v = mate P u) :
      (network P).Adj u v := by
    rcases h with ⟨hu,hv⟩|rfl
    · exact Or.inl (Prod.ext hu.symm (step _ _ hv))
    · by_cases r : reserved u.2
      · exact (hne (by simp [mate,r])).elim
      · exact Or.inr (Or.inr ⟨r,rfl⟩)
  rintro u v ⟨hne,hu|hv⟩
  · exact give hne hu
  · exact (give hne.symm hv).symm

private theorem supported_cut (P : Fin 3 → Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n))
    (support : ∀ u v, G.Adj u v → ∃ a, (mate P (u,a)).1 = v) (U : Set (Fin n)) :
    (edgeBoundary G U).ncard ≤ (baseCut (mate P) U).ncard := by
  classical
  let e (x : Fin n × Fin n) := if h : G.Adj x.1 x.2 then (support _ _ h).choose else (0 : Fin 8)
  have dest (x : Fin n × Fin n) (h : x ∈ edgeBoundary G U) : (mate P (x.1,e x)).1 = x.2 := by simpa [e,h.2.2] using (support _ _ h.2.2).choose_spec
  apply Set.ncard_le_ncard_of_injOn (fun x => (x.1,e x))
  · intro x hx; exact ⟨hx.1,(dest x hx) ▸ hx.2.1⟩
  · intro x hx y hy h
    exact Prod.ext (congrArg (fun p : Cloud n => p.1) h) ((dest _ hx).symm.trans ((congrArg (fun p => (mate P p).1) h).trans (dest _ hy)))

theorem small_side (P : Fin 3 → Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) (D : ℕ)
    (hD : 0 < D) (expand : HasEdgeExpansionAtLeast G (1/(D:ℚ)))
    (support : ∀ u v, G.Adj u v → ∃ a, (mate P (u,a)).1 = v)
    (S : Set (Cloud n)) (small : 2*S.ncard ≤ n*8) :
    S.ncard ≤ (8*(9*D+1))*(edgeBoundary (network P) S).ncard := by
  let R := mate P
  let t := (edgeBoundary (network P) S).ncard
  have incl : edgeBoundary (graph R) S ⊆ edgeBoundary (network P) S := fun _ h => ⟨h.1,h.2.1,contains_path P h.2.2⟩
  have le : (edgeBoundary (graph R) S).ncard ≤ t := Set.ncard_le_ncard incl
  have hp := (partial_card_le_boundary R S (by decide)).trans le
  have cut := cut_card_le_clouds S
  have full := full_cloud_card_le_cut S
  have g := expand (fullClouds S) (by rw [Fintype.card_fin]; omega)
  have dp : (0:ℚ) < D := by exact_mod_cast hD
  rw [one_div_mul_eq_div,div_le_iff₀ dp] at g
  have hi : (fullClouds S).ncard ≤ (edgeBoundary G (fullClouds S)).ncard * D := by exact_mod_cast g
  have bc := (supported_cut P G support (fullClouds S)).trans (full_base_cut_le R (mate_involutive P) S)
  have cb : (edgeBoundary G (fullClouds S)).ncard ≤ 9*t := by omega
  have hfull := hi.trans (Nat.mul_le_mul_right D cb)
  change _ ≤ _*t
  nlinarith only [hp,cut,hfull]

end Lax113256Proofs.PortCycles
