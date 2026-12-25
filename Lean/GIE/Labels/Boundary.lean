module

public import GIE.Labels.Expansion
public import GIE.Labels.Forward
public import GIE.Machine.Scale

@[expose] public section

/-!
# Uniform boundary service

A client fixes the register offset before compiling the algorithm. The
reply is independent of that choice, and the program and both exponents
are fixed before reading any data.
-/

namespace GIE.Labels

open GI GI.RAM GI.LogSquared.Feedback GIE.Machine

def BoundaryService (F : ℕ → ℕ → ℕ) : Prop :=
  ∃ answer : (z : Instance) → FullReply z.b,
    (∀ z, Correct z.left z.right (answer z)) ∧
    ∀ k : ℕ, ∃ (p : Program) (a c : ℕ), ∀ z : Instance,
      Charge p k z.input ((Codec.fullReply z.b).put (answer z)) (F a z.b * (z.size+2)^c)

theorem factorial_service : BoundaryService factorialScale := by
  refine ⟨fun z => solve z.left z.right, fun _ => solve_correct _ _, fun k => ?_⟩
  obtain ⟨p,t,b,run⟩ := Expansion.implementation k
  refine ⟨p,b,t+2*b,fun z s hs hc => ?_⟩
  exact (run z s hs hc).mono (factorial_price z.size z.b t b)

theorem factorial_solver : ∃ a, BoundarySolver (factorialScale a) := by
  obtain ⟨p,t,b,run⟩ := Expansion.runs
  refine ⟨b,p,t+2*b,fun z => ⟨solve z.left z.right,solve_correct _ _,?_⟩⟩
  obtain ⟨c,s,ev,out,fee⟩ := run z
  exact ⟨c,s,ev,out,fee.trans (factorial_price z.size z.b t b)⟩

end GIE.Labels
