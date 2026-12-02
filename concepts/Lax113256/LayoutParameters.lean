import Lax113256.WidthInstances
import Lax183560.Branchwidth
import Lax183560.Rankwidth
import Lax528502.MimWidth
import Lax825442.CliqueWidth
import Lax271696.CliqueExpr
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
---
title: Layout objectives and widths of vertex cuts
type: definition
---
Minimum Bisection counts the edges in a middle cut. Minimum Linear Arrangement sums all prefix cuts of an order. Carving-width, rank-width, boolean-width, mim-width and sim-width minimize a cut measure over binary branch decompositions. Their linear versions use prefixes of a single vertex order. Boolean-width uses the base-2 logarithm of the number of distinct unions of neighborhoods across the cut. A linear clique-width expression adds one vertex at each disjoint union.
-/

namespace Lax113256.LayoutParameters

open Lax113256.WidthInstances Lax113256.Hierarchies
open Lax183560 Lax271696.CliqueExpr

noncomputable section

def linearWidth {n : ℕ} (f : Side n → ℕ) : ℕ :=
  sInf {k | ∃ l : List (Fin n), Order l ∧ ∀ i : ℕ, f (l.take i).toFinset ≤ k}

def treeWidthOfCut {n : ℕ} (f : Side n → ℕ) : ℕ :=
  sInf {k | n = 0 ∨ ∃ T : BranchDecompositions.BinaryTree (Fin n), T.Valid Finset.univ ∧ T.cutWidth f ≤ k}

def bisection (G : CubicGraph) : ℕ := sInf {k | ∃ S : Side G.n, S.card = G.n/2 ∧ cut G S ≤ k}

def arrangement (G : CubicGraph) : ℕ := sInf {k | ∃ l : List (Fin G.n), Order l ∧
  (∑ i ∈ Finset.range G.n, cut G (l.take i).toFinset) ≤ k}

def hoodCount (G : CubicGraph) (S : Side G.n) : ℕ := by
  classical
  exact (S.powerset.image (fun X => (Finset.univ \ S).filter fun v => ∃ u ∈ X, G.graph.Adj u v)).card

/-- The matching is induced in the entire graph, including edges on either side. -/
def cutSim (G : CubicGraph) (S : Side G.n) : ℕ := by
  classical
  exact (Finset.univ.filter fun M : Finset (Fin G.n × Fin G.n) =>
    Lax528502.MimWidth.InducedMatching G.graph S M ∧
    ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ G.graph.Adj e.1 f.1 ∧ ¬ G.graph.Adj e.2 f.2).sup Finset.card

def Linear {n k : ℕ} : Expr n k → Prop
  | .leaf _ _ => True
  | .union l r => Linear l ∧ Linear r ∧ ((leafIds l).length = 1 ∨ (leafIds r).length = 1)
  | .addEdges _ _ e | .relabel _ _ e => Linear e

def linearCliqueWidth (G : CubicGraph) : ℕ :=
  sInf {k | G.n = 0 ∨ ∃ e : Expr G.n k, Linear e ∧ ValidFor e G.graph}

inductive Parameter where
  | branchwidth | carvingWidth | minimumBisection | minimumLinearArrangement
  | rankWidth | linearRankWidth | mimWidth | linearMimWidth | simWidth | linearSimWidth
  | cliqueWidth | linearCliqueWidth | booleanWidth | linearBooleanWidth

def Parameter.value (P : Parameter) (G : CubicGraph) : ℝ :=
  match P with
  | .branchwidth => Branchwidth.branchwidth G.graph
  | .carvingWidth => treeWidthOfCut (cut G)
  | .minimumBisection => bisection G
  | .minimumLinearArrangement => arrangement G
  | .rankWidth => Rankwidth.rankwidth G.graph
  | .linearRankWidth => linearWidth (CutRank.cutRank G.graph)
  | .mimWidth => Lax528502.MimWidth.mimWidth G.graph
  | .linearMimWidth => linearWidth (Lax528502.MimWidth.cutMim G.graph)
  | .simWidth => treeWidthOfCut (cutSim G)
  | .linearSimWidth => linearWidth (cutSim G)
  | .cliqueWidth => Lax825442.CliqueWidth.cliqueWidth G.graph
  | .linearCliqueWidth => Lax113256.LayoutParameters.linearCliqueWidth G
  | .booleanWidth => Real.logb 2 (treeWidthOfCut (hoodCount G))
  | .linearBooleanWidth => Real.logb 2 (linearWidth (hoodCount G))

end
end Lax113256.LayoutParameters
