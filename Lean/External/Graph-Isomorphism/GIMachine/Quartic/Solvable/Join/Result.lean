module

public import GIMachine.Quartic.Solvable.Join.Divide

@[expose] public section

/-!
# Uniform stack methods for quotient and residual affine transport
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Control.Join

open Derivation Formula Image GI.FiniteAlgebra.Transport

theorem runsDivide : Runs acceptDivide := by
  refine runs_of_range (fun a : Division => divideRule a.X a.C a.j a.high a.u a.hu a.out) ?_ ?_
  · intro α Γ q h
    exact (Word.bit Γ true).append (read_divide q h).1
  · intro α Γ q l he h z
    have hl : l = fun a =>
        (⟨(q a).high,reply (q a).X.act (q a).u,
          continuation (q a).X (q a).C (q a).j (q a).u (q a).hu⟩ : Link) := by
      funext a
      exact (Option.some.inj (he a)).symm
    subst l
    exact correct_divide q h z

end GI.RAM.First.Quartic.Inflation.Solvable.Control.Join
