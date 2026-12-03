import Lax641446.GapReduction
import Lax323828Proofs.RegisteredBridge.TM2Functions
import Lax323828Proofs.RegisteredBridge.MultitapeTransducer

namespace Lax113256Proofs.EncodedPrograms

open Lax641446.GapReduction Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
open Lax323828Proofs.RegisteredBridge Turing FiniteEncoding StackEncoding

set_option backward.isDefEq.respectTransparency false
variable {α β : Type} {ea : α → BitString} {eb : β → BitString} {f : α → β}

/-- Run the finite-stack simulation for the machine's time bound on every word. On encoded
inputs it halts with exactly the prescribed output. This also gives a total extension to
malformed inputs as required by the bit-string computation library. -/
theorem extend (h : Polytime ea eb f) : ∃ g : BitString → BitString, g ∈ FP ∧ ∀ a, g (ea a) = eb (f a) := by
  classical
  obtain ⟨M,finite⟩ := h
  let : Fintype M.tm.K := M.tm.kFin
  let : Fintype M.tm.Λ := M.tm.ΛFin
  let : Fintype M.tm.σ := M.tm.σFin
  let (k : M.tm.K) : Fintype (M.tm.Γ k) := Fintype.ofFinite (M.tm.Γ k)
  obtain ⟨ruler,hr,len⟩ := Cobham.exists_ruler M.time
  have run := compile_run M.tm.m (fun z => initList M.tm (z.map M.inputAlphabet.symm)) ruler
    (init_encode_mem_FP M.tm M.inputAlphabet.symm) hr (init_stack_length M.tm M.inputAlphabet.symm)
  have out := mem_FP_comp run (mem_FP_comp (stack_mem_FP M.tm.k₁) (unpack_mem_FP M.outputAlphabet))
  refine ⟨_,out,fun a => ?_⟩
  have exec := M.outputsFun a
  have final : (totalStep M.tm.m)^[(ruler (ea a)).length]
      (initList M.tm ((ea a).map M.inputAlphabet.symm)) =
      haltList M.tm ((eb (f a)).map M.outputAlphabet.symm) :=
    total_run_after_halt M.tm.m exec.evals_in_steps rfl (exec.steps_le_m.trans (len (ea a)))
  dsimp only [Function.comp_apply]
  rw [final,stack_encode,unpack_packets]
  simp [haltList,List.map_map]

theorem realize (ea : α → BitString) (eb : β → BitString) (f : α → β)
    (g : BitString → BitString) (run : g ∈ FP) (spec : ∀ a, g (ea a) = eb (f a)) : Polytime ea eb f := by
  obtain ⟨M⟩ := FP_registered_computer run
  obtain ⟨N,_,finite⟩ := FiniteAlphabet.binary_computer M
  refine ⟨{ tm := N.tm
            inputAlphabet := N.inputAlphabet
            outputAlphabet := N.outputAlphabet
            time := N.time
            outputsFun := ?_ },finite⟩
  intro a
  rw [← spec a]
  exact N.outputsFun (ea a)

end Lax113256Proofs.EncodedPrograms
