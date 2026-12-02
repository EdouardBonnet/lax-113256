import Lax113256.Hierarchies
import Lax183560.TreeDepth
import Lax228581.Treewidth
import Lax920634.EdgeExpansion
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
---
title: Width and expansion of cubic bipartite graphs
type: definition
---
An instance consists of a numbered simple cubic bipartite graph and a positive integer threshold. A vertex order witnesses its cutwidth bound when every prefix has at most that many crossing edges. Treewidth and treedepth use tree decompositions and elimination forests.
-/

namespace Lax113256.WidthInstances

open Lax113256.Hierarchies Lax641446.GapReduction

structure CubicGraph where
  n : ℕ
  graph : SimpleGraph (Fin n)
  cubic : ∀ v, (graph.neighborSet v).ncard = 3
  bipartite : graph.IsBipartite

noncomputable def unitWeight (G : CubicGraph) : Weight G.n := by
  classical exact fun u v => if G.graph.Adj u v then 1 else 0

noncomputable def cut (G : CubicGraph) (S : Side G.n) : ℕ :=
  (Lax920634.EdgeExpansion.edgeBoundary G.graph (S : Set (Fin G.n))).ncard

def Order {n : ℕ} (l : List (Fin n)) : Prop := l.Perm (List.finRange n)

noncomputable def cutwidth (G : CubicGraph) : ℕ :=
  sInf {k | ∃ l : List (Fin G.n), Order l ∧ ∀ i : ℕ, cut G (l.take i).toFinset ≤ k}

structure Instance where
  G : CubicGraph
  k : ℕ
  positive : 0 < k

noncomputable def Instance.bits (I : Instance) : BitString := by
  classical
  exact encodeNat I.G.n ++ (List.finRange I.G.n).flatMap (fun u =>
    (List.finRange I.G.n).map (fun v => decide (I.G.graph.Adj u v))) ++ encodeNat I.k

def Expands (G : CubicGraph) (H D : ℕ) : Prop := ∀ S : Side G.n,
  H * S.card * (G.n - S.card) ≤ D * G.n^2 * cut G S

end Lax113256.WidthInstances
