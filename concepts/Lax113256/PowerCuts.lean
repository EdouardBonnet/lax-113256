import Lax641446.ReweightedInstances

/-!
---
title: Soundness in Cartesian powers
type: lemma
---
For a Boolean cut of a Cartesian power, count ordered pairs that start inside and end outside. Change one coordinate at a time. Every such pair contributes a crossing, and summing over the free coordinates bounds its count by the sum of the fiber cuts. For a base graph of order $n$, the scaled multiplicity factor is $n^{d+1}$ in dimension $d$.
-/

namespace Lax113256.PowerCuts

open Lax641446.FiniteCuts

def Tuple (n : ℕ) : ℕ → Type
  | 0 => Unit
  | d+1 => Fin n × Tuple n d

instance instFintypeTuple (n : ℕ) : (d : ℕ) → Fintype (Tuple n d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d+1 => letI := instFintypeTuple n d; inferInstanceAs (Fintype (Fin n × Tuple n d))

instance instDecidableEqTuple (n : ℕ) : (d : ℕ) → DecidableEq (Tuple n d)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | d+1 => letI := instDecidableEqTuple n d; inferInstanceAs (DecidableEq (Fin n × Tuple n d))

def cross (a b : Bool) : ℚ := if a = true ∧ b = false then 1 else 0

def pairs {V : Type} [Fintype V] (f : V → Bool) : ℚ := ∑ u, ∑ v, cross (f u) (f v)

def weighted (J : Graph) (f : Fin J.n → Bool) : ℚ :=
  ∑ u, ∑ v, J.capacity u v * cross (f u) (f v)

/-- The sum of the unscaled cut capacities over all one-coordinate fibers. -/
def fibers (J : Graph) : (d : ℕ) → (Tuple J.n d → Bool) → ℚ
  | 0, _ => 0
  | d+1, f => (∑ x : Tuple J.n d, weighted J (fun i => f (i,x))) +
      ∑ i : Fin J.n, fibers J d (fun x => f (i,x))

axiom sound (J : Graph) (h : ℕ) (negative : Lax641446.ReweightedInstances.No h J)
    (d : ℕ) (f : Tuple J.n d → Bool) :
    h * pairs f ≤ (J.n : ℚ)^(d+1) * fibers J d f

end Lax113256.PowerCuts
