import Lax113256.LayoutBounds

/-!
---
title: Encoding the layout threshold
type: lemma
---
The layout reductions use the same graph. They add 1 to the supplied threshold and, for Minimum Linear Arrangement, multiply it by the graph order. These integer operations and copying the adjacency matrix are polynomial in the explicit binary encoding.
-/

namespace Lax113256.LayoutThreshold

open Lax113256.WidthInstances Lax113256.LayoutParameters Lax113256.LayoutBounds Lax641446.GapReduction

def output (P : Parameter) (I : Lax113256.WidthInstances.Instance) : Lax113256.WidthInstances.Instance where
  G := I.G
  k := scale P I.G * (I.k+1)
  positive := Nat.mul_pos (by cases P <;> simp [scale]) (Nat.zero_lt_succ _)

axiom writer (P : Parameter) (R : Formula → Lax113256.WidthInstances.Instance)
    (time : Polytime encodeFormula Instance.bits R) :
    Polytime encodeFormula Instance.bits (fun F => output P (R F))

end Lax113256.LayoutThreshold
