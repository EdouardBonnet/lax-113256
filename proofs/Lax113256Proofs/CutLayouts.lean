import Lax113256Proofs.Carving
import Lax113256Proofs.CutMatchings
import Lax113256Proofs.LayoutBounds

namespace Lax113256Proofs.CutLayouts

open Lax113256.Hierarchies Lax113256.WidthInstances Lax113256.LayoutParameters Lax113256.LayoutBounds
open Lax183560 Lax113256Proofs.Carving Lax113256Proofs.CutMatchings
open scoped Classical

noncomputable section

private def optimum {n : ℕ} (linear : Bool) (f : Side n → ℕ) :=
  if linear then linearWidth f else treeWidthOfCut f

private theorem tree_witness {n : ℕ} (hn : n ≠ 0) (f : Side n → ℕ) :
    ∃ T : BranchDecompositions.BinaryTree (Fin n), T.Valid Finset.univ ∧ T.cutWidth f ≤ treeWidthOfCut f := by
  obtain ⟨t,vt,_⟩ := Lax113256Proofs.WeightedHierarchy.terminal_tree (fun _ _ : Fin n => (0 : ℚ))
    (fun _ _ => le_rfl) (fun _ _ => rfl) Finset.univ ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  have has : {k : ℕ | n = 0 ∨ ∃ T : BranchDecompositions.BinaryTree (Fin n),
    T.Valid Finset.univ ∧ T.cutWidth f ≤ k}.Nonempty := ⟨_,Or.inr ⟨t,vt,le_rfl⟩⟩
  exact (Nat.sInf_mem has).resolve_left hn

private theorem tree_transfer {n : ℕ} (f g : Side n → ℕ) {a b : ℕ}
    (bound : ∀ S, f S ≤ a → g S ≤ b) (T : BranchDecompositions.BinaryTree (Fin n))
    (small : T.cutWidth f ≤ a) : T.cutWidth g ≤ b := by
  induction T with
  | leaf v => exact bound _ small
  | fork l r il ir =>
    simp only [BranchDecompositions.BinaryTree.cutWidth,max_le_iff] at small ⊢
    exact ⟨bound _ small.1,il small.2.1,ir small.2.2⟩

private theorem upper (G : CubicGraph) {b k : ℕ} (small : HasLoad (unitWeight G) b)
    (linear : Bool) (f : Side G.n → ℕ) (compare : ∀ S, cut G S ≤ b → f S ≤ k) : optimum linear f ≤ k := by
  cases linear with
  | false =>
    apply Nat.sInf_le
    by_cases h : G.n = 0
    · exact Or.inl h
    obtain ⟨T,valid,hT⟩ := tree_witness h (cut G)
    exact Or.inr ⟨T,valid,tree_transfer _ _ compare T (hT.trans (tree_upper G b small))⟩
  | true =>
    obtain ⟨l,order,prefixes⟩ := Lax113256Proofs.LayoutBounds.small_prefixes G b small
    exact Nat.sInf_le ⟨l,order,fun i => compare _ (prefixes i)⟩

private theorem balanced_optimum {n : ℕ} (hn : 2 ≤ n) (f : Side n → ℕ) (linear : Bool) :
    ∃ S : Side n, n ≤ 3*S.card ∧ 3*S.card ≤ 2*n ∧ f S ≤ optimum linear f := by
  cases linear with
  | false =>
    obtain ⟨T,valid,hT⟩ := tree_witness (by omega) f
    have len : T.leaves.length = n := by
      rw [← List.toFinset_card_of_nodup valid.1,valid.2,Finset.card_univ,Fintype.card_fin]
    obtain ⟨S,s,b,w⟩ := balanced_node hn f T valid.1 (by omega)
    exact ⟨S,s,b,w.trans hT⟩
  | true =>
    have has : {k : ℕ | ∃ l : List (Fin n), Order l ∧ ∀ i : ℕ, f (l.take i).toFinset ≤ k}.Nonempty :=
      ⟨Finset.univ.sup f,List.finRange n,List.Perm.refl _,fun i => Finset.le_sup (f := f) (Finset.mem_univ _)⟩
    obtain ⟨l,o,p⟩ := Nat.sInf_mem has
    have card := Lax113256Proofs.LayoutBounds.prefix_card o (n/2) (Nat.div_le_self ..)
    exact ⟨_,by rw [card]; omega,by rw [card]; omega,p (n/2)⟩

private theorem empty_fin (n : ℕ) : IsEmpty (Fin n) ↔ n = 0 := by
  cases n with
  | zero => exact ⟨fun _ => rfl,fun _ => inferInstance⟩
  | succ n => exact ⟨fun e => (e.false 0).elim,fun h => (Nat.succ_ne_zero n h).elim⟩

private theorem rank_eq (G : CubicGraph) :
    Rankwidth.rankwidth G.graph = treeWidthOfCut (CutRank.cutRank G.graph) := by
  unfold Rankwidth.rankwidth Rankwidth.HasRankwidthAtMost treeWidthOfCut
  simp only [empty_fin]

private theorem mim_eq (G : CubicGraph) :
    Lax528502.MimWidth.mimWidth G.graph = treeWidthOfCut (Lax528502.MimWidth.cutMim G.graph) := by
  unfold Lax528502.MimWidth.mimWidth treeWidthOfCut
  congr 1
  ext k
  constructor
  · rintro ⟨(_|t),ht⟩
    · exact Or.inl ((empty_fin _).mp ht)
    · exact Or.inr ⟨t,ht⟩
  · rintro (hn|⟨t,v,p⟩)
    · exact ⟨none,(empty_fin _).mpr hn⟩
    · exact ⟨some t,v,p⟩

private theorem integer_estimates (P : Parameter) (linear : Bool) (f : ∀ G : CubicGraph, Side G.n → ℕ)
    (sc : ∀ G, scale P G = 1) (val : ∀ G, P.value G = (optimum linear (f G) : ℝ))
    (hi : ∀ G S, f G S ≤ cut G S) (lo : ∀ G S, cut G S ≤ 24*f G S) : Estimates P := by
  constructor
  · intro G b small
    rw [val,sc]
    have le := upper G small linear (f G) (fun S h => (hi G S).trans h)
    simp only [Nat.cast_one,one_mul]
    exact_mod_cast le.trans (Nat.le_add_right b 2)
  · intro G H D hn _ _ _ expand
    obtain ⟨S,s,b,h⟩ := balanced_optimum hn (f G) linear
    have due := (balanced_boundary hn expand s b).trans (Nat.mul_le_mul_left _ ((lo G S).trans (Nat.mul_le_mul_left _ h)))
    rw [val,sc]
    simp only [Nat.cast_one,mul_one]
    exact_mod_cast (show H ≤ 1000*D*(optimum linear (f G)+1) by
      nlinarith only [due,Nat.zero_le D,Nat.zero_le (D*optimum linear (f G))])

/--
---
conclusion: Lax113256.LayoutBounds.rank_and_matchings
---
An induced matching in the whole cubic graph lies across every cut in size at least
$1/24$ of the boundary. Its endpoints give an identity submatrix. All
three measures are bounded above by the boundary. Apply these bounds to a balanced
subtree or a middle prefix and use the positive hierarchy for the reverse estimate.
-/
theorem rank_and_matchings : Estimates .rankWidth ∧ Estimates .linearRankWidth ∧
    Estimates .mimWidth ∧ Estimates .linearMimWidth ∧ Estimates .simWidth ∧ Estimates .linearSimWidth := by
  have lo G S := (sim_lower G S).trans (Nat.mul_le_mul_left _ (sim_le_mim G S))
  have hi G S := (sim_le_mim G S).trans (mim_upper G S)
  exact ⟨integer_estimates _ false (fun G => CutRank.cutRank G.graph) (fun _ => rfl)
      (fun G => by simp [Parameter.value,rank_eq,optimum]) rank_upper rank_lower,
    integer_estimates _ true (fun G => CutRank.cutRank G.graph) (fun _ => rfl) (fun _ => rfl) rank_upper rank_lower,
    integer_estimates _ false (fun G => Lax528502.MimWidth.cutMim G.graph) (fun _ => rfl)
      (fun G => by simp [Parameter.value,mim_eq,optimum]) mim_upper lo,
    integer_estimates _ true (fun G => Lax528502.MimWidth.cutMim G.graph) (fun _ => rfl) (fun _ => rfl) mim_upper lo,
    integer_estimates _ false cutSim (fun _ => rfl) (fun _ => rfl) hi sim_lower,
    integer_estimates _ true cutSim (fun _ => rfl) (fun _ => rfl) hi sim_lower⟩

private theorem log_pow_two (k : ℕ) : Real.logb 2 ((2:ℝ)^k) = k := by
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]

private theorem boolean_estimates (P : Parameter) (linear : Bool) (sc : ∀ G, scale P G = 1)
    (val : ∀ G, P.value G = Real.logb 2 (optimum linear (hoodCount G))) : Estimates P := by
  constructor
  · intro G b small
    let k := optimum linear (hoodCount G)
    have cap : k ≤ 2^b := upper G small linear (hoodCount G)
      (fun S h => (hood_upper G S).trans (Nat.pow_le_pow_right (by decide) h))
    rw [val,sc]
    simp only [Nat.cast_one,one_mul]
    change Real.logb 2 k ≤ _
    by_cases zero : k = 0
    · simp [zero]; positivity
    have pos : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero zero
    have realcap : (k : ℝ) ≤ (2:ℝ)^b := by exact_mod_cast cap
    have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) pos realcap
    rw [log_pow_two] at h
    linarith
  · intro G H D hn _ _ _ expand
    let k := optimum linear (hoodCount G)
    obtain ⟨S,s,b,h⟩ := balanced_optimum hn (hoodCount G) linear
    obtain ⟨M,m,ind,_⟩ := whole_matching G S
    have enough : 2^M.card ≤ k := (matching_hood G S M ind).trans h
    have realEnough : (2:ℝ)^M.card ≤ k := by exact_mod_cast enough
    have log := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity : 0 < (2:ℝ)^M.card) realEnough
    rw [log_pow_two] at log
    have p := (balanced_boundary hn expand s b).trans (Nat.mul_le_mul_left _ m)
    have realp : (H : ℝ) ≤ 9*D*(24*(M.card:ℝ)) := by exact_mod_cast p
    rw [val,sc]
    simp only [Nat.cast_one,mul_one]
    change (H:ℝ) ≤ 1000*D*(Real.logb 2 k+1)
    have large := mul_le_mul_of_nonneg_left log (show (0:ℝ) ≤ D by positivity)
    nlinarith only [realp,large,show (0:ℝ) ≤ D by positivity,show (0:ℝ) ≤ D*M.card by positivity]

/--
---
conclusion: Lax113256.LayoutBounds.boolean_widths
---
Across a cut an induced matching of size $j$ gives $2^j$ distinct unions of neighborhoods.
All unions are subsets of the endpoints on the far side. Apply these two counts before
taking the base-2 logarithm of the optimal width.
-/
theorem boolean_widths : Estimates .booleanWidth ∧ Estimates .linearBooleanWidth :=
  ⟨boolean_estimates _ false (fun _ => rfl) (fun _ => rfl),
    boolean_estimates _ true (fun _ => rfl) (fun _ => rfl)⟩

/--
---
conclusion: Lax113256.LayoutBounds.decomposition_widths
---
Use the carving, matching and cut-rank, or neighborhood-union estimates for each vertex
cut objective. Edge branchwidth and the two clique-width objectives use their own comparisons.
-/
theorem decomposition_widths (P : Parameter) (hb : P ≠ .minimumBisection)
    (ha : P ≠ .minimumLinearArrangement) : Estimates P := by
  obtain ⟨rank,linearRank,mim,linearMim,sim,linearSim⟩ := Lax113256.LayoutBounds.rank_and_matchings
  obtain ⟨boolean,linearBoolean⟩ := Lax113256.LayoutBounds.boolean_widths
  have branch := Lax113256.LayoutBounds.edge_branchwidth
  obtain ⟨clique,linearClique⟩ := Lax113256.LayoutBounds.label_widths
  have carving := Lax113256.LayoutBounds.carving
  cases P <;> first | assumption | contradiction

end
end Lax113256Proofs.CutLayouts
