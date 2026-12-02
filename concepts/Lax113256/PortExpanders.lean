import Lax113256.WidthInstances

/-!
---
title: Bipartite expanders with paired ports
type: lemma
---
For every requested number $b\ge1$ of incidences there is a polynomial-time constructible simple bipartite graph of order at most $cb$. All degrees are 2 or 3. The degree-2 vertices induce a matching of at least $b+2$ edges, and the edge expansion is at least $1/A$ for an absolute integer $A\ge1$. This is Lemma 5.
-/

namespace Lax113256.PortExpanders

open Lax641446.GapReduction Lax920634.EdgeExpansion

structure Gadget where
  n : ℕ
  graph : SimpleGraph (Fin n)

noncomputable def Gadget.bits (F : Gadget) : BitString := by
  classical
  exact encodeNat F.n ++ (List.finRange F.n).flatMap (fun u =>
    (List.finRange F.n).map (fun v => decide (F.graph.Adj u v)))

def ports (F : Gadget) : Set (Fin F.n) := {v | (F.graph.neighborSet v).ncard = 2}

def Family (c A : ℕ) : Prop :=
  ∃ F : ℕ → Gadget, Polytime (fun b => List.replicate b true) Gadget.bits F ∧ ∀ b, 0 < b →
    let J := F b
    J.n ≤ c*b ∧ J.graph.IsBipartite ∧
    (∀ v, (J.graph.neighborSet v).ncard = 2 ∨ (J.graph.neighborSet v).ncard = 3) ∧
    (∀ v ∈ ports J, (J.graph.neighborSet v ∩ ports J).ncard = 1) ∧
    2*(b+2) ≤ (ports J).ncard ∧
    ∀ U : Set (Fin J.n), min U.ncard Uᶜ.ncard ≤ A * (edgeBoundary J.graph U).ncard

axiom family : ∃ c A : ℕ, 0 < c ∧ 0 < A ∧ Family c A

end Lax113256.PortExpanders
