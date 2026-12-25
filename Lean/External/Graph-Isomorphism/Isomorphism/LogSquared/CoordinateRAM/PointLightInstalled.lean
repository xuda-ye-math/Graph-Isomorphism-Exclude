module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightRequest

@[expose] public section

/-! # The stored response is the weighted execution on the actual projected node -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq

variable (a : PointBoard) [Fintype a.I]
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (M : LineModel a.A F V) {r n : ℕ} (h : LinearLayout a.A a.w a.u r a.p) (main : CFSG)
    (b : Basis (Fin n) F V) (v z : V)

open GI.LogSquared.Models
open GI.LogSquared.Positions.Mixed
variable (c : CoverFacts) (f : PolarFacts)
    [Fact a.p.Prime] [Finite F] [DecidableEq F] [Algebra (ZMod a.p) F]
    {e : ℕ} (field : Basis (Fin e) (ZMod a.p) F)


open BranchPlan BranchPlan.Reached
variable {l : Reached (a.installedPlan M h main b v z c f field)}
    (t : l.Hit (a.installedStore M h main b v z c f field))
    (i : Ticket a.D (a.D.context M) v l.k) (hi : i ∈ t.tickets)

set_option maxHeartbeats 230000 in
theorem installed_ticket :
    Solvable.reply t.deck.right (t.light i) =
      Solvable.reply l.outsideAct
        (weightedLight a.D h a.s a.embedFixed l.k (a.D.context M) v z
          (ones a.D (a.D.context M) v) l.t.val l.j l.q t.start (a.D.pulled M).disjoint
          t.gens t.top i b (GI.LogSquared.Positions.Mixed.Chart.initialList a.D h a.s)
          (initial_generated a.D a.upper.subtype (a.D.presentation h a.s).actual
            (a.D.presentation h a.s).actual_top h.slots) field
          (SpanField.extend field (GI.SingleExponential.installedSolver a.p)) hi).answer :=
  t.requested_word i hi

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
