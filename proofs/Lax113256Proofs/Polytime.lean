import Lax641446.GapReduction
import Lax434930Proofs.FiniteAlphabet
import Lax434930Proofs.PolynomialComposition

namespace Lax113256Proofs.Polytime

open Lax641446.GapReduction Lax434930Proofs Turing

set_option backward.isDefEq.respectTransparency false in
theorem compose {α β γ : Type} {a : α → BitString} {b : β → BitString} {c : γ → BitString}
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

end Lax113256Proofs.Polytime
