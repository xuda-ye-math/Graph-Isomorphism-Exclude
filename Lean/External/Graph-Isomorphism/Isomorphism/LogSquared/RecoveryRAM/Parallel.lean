module

public import Isomorphism.LogSquared.RecoveryRAM.Replay

@[expose] public section

/-! # Comparing runs without unfolding either underlying solver -/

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

open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart

namespace Link
variable {z : ProjectedPlay.Route} {a : Link z} (h : a.Matches) (q : z.N.VectorPair)
include h

theorem log_eq :
    a.board.parent.port.log (a.board.parent.B.run q) = z.stage.port.log (z.stage.B.run q) :=
  congrArg (fun b => z.port.log b) (h q).symm

theorem out_eq :
    a.board.parent.reply (a.board.parent.port.output (a.board.parent.B.run q)) =
      z.stage.reply (z.stage.port.output (z.stage.B.run q)) :=
  congrArg (fun b => z.reply (z.port.output b)) (h q).symm

end Link

end GI.LogSquared.Wide.Wire.RecoveryPlay
end
