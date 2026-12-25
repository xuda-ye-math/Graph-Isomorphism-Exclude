module

public import Isomorphism.LogSquared.RecoveryRAM.Fill

@[expose] public section

/-! # The validated ambient table gives the answer in the original numbering -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.RecoveryPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


open GI.RAM.First.Quartic.Inflation
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Ordinary GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.Bound GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.RAM.Quartic
open ProjectedPlay
open GI.RAM.First.Quartic.Inflation.Affine.Induced

namespace Board
variable (b : Board)

def Exchanges := ∀ (I : GI.Tables.Input b.N.G) (hi : I.measure b.T ≤ (b.n^12)^14),
  ∃ (bound : I.measure b.T ≤ b.port.N)
    (margin : Labels.Margin b.split b.port.F b.port.c b.port.w b.port.u b.port.N),
    (b.A I hi).body = (b.port.tables b.split I bound margin).body

variable (q : b.N.VectorPair)

variable (hv : b.child.Valid)

abbrev bound := (b.C.small (b.grid q) b.hg b.hb (b.passes q hv)).measure b.hb b.hg
abbrev last := (b.A (b.table q hv) (b.bound q hv)).body

theorem finish :
    VectorRoute.finish b.C b.hg b.hb b.A (b.grid q) = b.last q hv := by
  unfold VectorRoute.finish
  rw [dite_eq_left (b.passes q hv)]

theorem log_solve :
    b.port.log (b.fill q) ++ b.port.log (b.last q hv) = b.port.log (b.solve.run q) := by
  simp only [Sweep.Port.log,events,solve,VectorRoute.recover,Query.requests,
    Query.requests_bind,List.flatMap_append]
  rw [← b.finish q hv]

theorem answer :
    Solvable.reply b.T.action (b.port.output (b.last q hv)) =
      b.parent.reply (b.port.output (b.solve.run q)) := by
  rw [Affine.Seed.reply_eq b.view b.hg,← b.finish q hv]
  simp only [Sweep.Port.output,solve,VectorRoute.recover,Query.run]
  erw [Query.run_bind]
  rfl

end Board

end GI.LogSquared.Wide.Wire.RecoveryPlay
end
