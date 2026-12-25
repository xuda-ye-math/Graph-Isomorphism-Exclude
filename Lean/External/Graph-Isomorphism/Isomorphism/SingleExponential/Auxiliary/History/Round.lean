module

public import Isomorphism.SingleExponential.Auxiliary.History.Both

@[expose] public section

/-!
# Rewriting a history step as two endpoint tests
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM

namespace Equation

variable (t : Equation) {C : Subalgebra t.F t.M}
    (u : t.basic C)

abbrev cut : t.Request where
  C := other t.g.support C
  D := t.f.support.span C
  a := u.rightRows
  b := u.leftRows
  y := u.target
  z := u.target
  u := u.target
  exact := u.exact.trans (necessary t.f.support t.g.support C u.inside)

theorem step_bad (b : t.Bad) (he : (t.cut u).solve = .inl b) :
    u.step t.d = .inl b := by
  unfold Record.step
  dsimp only
  rw [show Regular.probe t.f t.g t.T t.d
    u.rightRows u.leftRows u.target u.target u.target (t.cut u).exact = _ from he]

theorem step_good (v : (t.cut u).Pair) (he : (t.cut u).solve = .inr v) :
    u.step t.d = .inr (u.combine v.1 v.2) := by
  unfold Record.step
  dsimp only
  rw [show Regular.probe t.f t.g t.T t.d
    u.rightRows u.leftRows u.target u.target u.target (t.cut u).exact = _ from he]


end Equation

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
