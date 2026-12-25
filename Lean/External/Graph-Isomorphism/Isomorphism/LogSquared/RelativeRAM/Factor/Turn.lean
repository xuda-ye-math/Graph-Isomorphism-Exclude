module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Evaluate

@[expose] public section

/-! # Transferring the normalizer action through the selected chart -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeFactorPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.RelativeCascade (allowance capacity)

open GI.Abelian.Realize GI.Height.Compute GI.Tables.Label.Decode
namespace Work
variable (z : Problem) (t : Request z)

namespace Chart
variable (c : Chart z t)


variable (g : z.x.H) (hf : (seed z t).moved g = (seed z t).T)

abbrev automorphism : MulAut (Alt c.m) :=
  (c.e.symm.trans (GI.RAM.First.Affine.Chart.Transport.turn (seed z t) g hf)).trans c.e

def rule : Direct.Coordinate.Rule (seed z t) c.m :=
  fun u h => Label.Decode.decode c.large (c.automorphism z t u h)

theorem project (a : Alt c.m) :
    c.hom z t (Direct.Coordinate.turnLift (seed z t) g hf (c.lift z t a)) =
      c.automorphism z t g hf a := by
  change c.e (Factors.projection (seed z t) _) = c.e
    (GI.RAM.First.Affine.Chart.Transport.turn (seed z t) g hf (c.e.symm a))
  have eq : c.e.symm a = Factors.projection (seed z t) (c.lift z t a) :=
    c.e.symm_apply_eq.mpr (c.section_eq z t a).symm
  rw [eq]
  exact congrArg c.e (Subtype.ext ((part z t).move_project g (c.lift z t a).val))

end Chart
end Work

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
