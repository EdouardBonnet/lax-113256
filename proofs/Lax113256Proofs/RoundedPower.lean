import Lax113256.RoundedPower
import Lax434930Proofs.FiniteAlphabet
import Lax434930Proofs.PolynomialComposition

namespace Lax113256Proofs.RoundedPower

open Lax641446.FiniteCuts Lax641446.GapReduction Lax113256.Hierarchies Lax113256.PowerCuts
open Lax113256.RoundedPower Lax434930Proofs Turing

set_option backward.isDefEq.respectTransparency false in
private theorem compose {α β γ : Type} {a : α → BitString} {b : β → BitString} {c : γ → BitString}
    {f : α → β} {g : β → γ} (first : Polytime a b f) (second : Polytime b c g) :
    Polytime a c (g ∘ f) := by
  obtain ⟨M,_⟩ := first
  obtain ⟨N,_⟩ := second
  obtain ⟨T⟩ := PolynomialComposition.comp M N
  let : Fintype (T.tm.Γ T.tm.k₁) := Fintype.ofEquiv Bool T.outputAlphabet.symm
  let R : TM2ComputableInPolyTime a c (g ∘ f) :=
    { tm := FiniteAlphabet.restrict T.tm
      inputAlphabet := (FiniteAlphabet.inputEquiv T.tm).trans T.inputAlphabet
      outputAlphabet := (FiniteAlphabet.outputEquiv T.tm).trans T.outputAlphabet
      time := T.time
      outputsFun x :=
        { steps := (T.outputsFun x).steps
          steps_le_m := (T.outputsFun x).steps_le_m
          evals_in_steps := by
            have h := FiniteAlphabet.outputs T.tm ((a x).map T.inputAlphabet.symm)
              ((c ((g ∘ f) x)).map T.outputAlphabet.symm) (T.outputsFun x).steps
              (Time.Run.of_iterate (T.outputsFun x).evals_in_steps)
            simpa only [List.map_map] using! h.iterate } }
  exact ⟨R,FiniteAlphabet.restrict_finite T.tm⟩

/--
---
conclusion: Lax113256.RoundedPower.construct
---
Number tuples in base $n$, compute their Cartesian capacities coordinate by coordinate, and round the scaled result upwards. Compose the graph writer with the writer of the base graph.
-/
theorem construct (d : ℕ) (hd : 0 < d) (J : Formula → Graph)
    (time : Polytime encodeFormula encodeGraph J) :
    ∃ M : Formula → Multigraph, Polytime encodeFormula Multigraph.bits M ∧ ∀ F,
      ∃ e : Tuple (J F).n d ≃ Fin (M F).n, Numbered (J F) d (M F) e := by
  refine ⟨fun F => roundedGraph (J F) d, compose time (writer d hd),?_⟩
  intro F
  refine ⟨tupleIndex (J F).n d,?_⟩
  intro x y
  change ⌈((J F).n : ℚ)^(d+1) * rawEdge (J F) d
    ((tupleIndex (J F).n d).symm ((tupleIndex (J F).n d) x))
    ((tupleIndex (J F).n d).symm ((tupleIndex (J F).n d) y))⌉₊ = _
  rw [(tupleIndex (J F).n d).symm_apply_apply x,(tupleIndex (J F).n d).symm_apply_apply y]

end Lax113256Proofs.RoundedPower
