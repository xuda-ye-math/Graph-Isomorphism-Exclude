module

public import Isomorphism.LogSquared.CoreRAM.Block
public import Isomorphism.LogSquared.Feedback.Standalone

@[expose] public section

/-! # A standalone program from a uniform transformation

The caller supplies a unary degree header and a payload. The machine
computes the internal reserve before evaluating the transformation.
-/

set_option autoImplicit false
namespace GI.LogSquared.CoreRAM
open GI.RAM GI.RAM.First.Labels GI.LogSquared.Feedback

universe u
variable {ι : Type u}

def Executes (d : ι → ℕ) (q out : ι → Bits) : Prop :=
  ∃ (p : Program) (a b : ℕ), ∀ i,
    RunsIn p (header (d i) (q i)) (out i)
      (LogSquaredBudget a b (header (d i) (q i)).length (d i))

theorem execute (d : ι → ℕ) (q out : ι → Bits)
    (h : Transform (fun i => expanded (d i) (q i)) out) :
    Executes d q out := by
  obtain ⟨P,a,b,run⟩ := compile d q out h
  let N := fun i => (header (d i) (q i)).length
  have jobs : Implements 5 N d (fun i => header (d i) (q i)) out := by
    refine ⟨P 5,a,b,?_⟩
    intro i s clean empty
    refine (run 5 i s clean empty.1 empty.2.1 empty.2.2).mono (LogSquaredBudget.mono ?_ le_rfl)
    simp [N,header]
  exact standalone jobs (fun _ => le_rfl)

end GI.LogSquared.CoreRAM
