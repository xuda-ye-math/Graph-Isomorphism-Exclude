module

public import Isomorphism.LogSquared.SeriesRAM.Matrix

@[expose] public section

/-! # The final recursive call receives a compressed parent matrix -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Cascade

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.TablesRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

namespace Section
variable {x : Fiber} (v : Section x)

variable (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ x.X.w+1)
    (r : Rates) (hd : 5 ≤ x.X.d)

theorem grid_small :
    SmallCells x.s (x.X.output (v.grid main he r hd)) := by
  have prices := Series.callReserve x.fee r (minimum x)
  have seen := Series.visit_trace x.D v.ρ x.h x.fee x.X.f main he r hd v.K v.narrow.1
    (v.next main he r hd) v.kernel v.M prices (capacity x) v.rows (max_le_iff.mp v.cut).1
    (Series.metered x.D x.h x.fee x.X.f main he r hd v.tail v.narrow.2
      prices (capacity x) (max_le_iff.mp v.cut).2)
  apply Series.matrix_short x.X.f (v.align main he r hd)
  intro a b
  unfold align Series.align
  cases transporter x.D.base v.p.action a b with
  | none => exact fun _ h => by contradiction
  | some z => exact (seen a z.rep).2.1

def upper :=
  v.follow v.p.action v.p.kernel (x.X.output (v.grid main he r hd))
    (v.p.count_pos v.pos) (v.p.count_le.trans v.rows)

theorem upper_ok : Descends v.node (v.upper main he r hd) :=
  v.shorter _ _ _ _ _ (v.grid_small main he r hd)

def calls : List Call :=
  v.matrixCalls main he r hd ++ [child main he r hd (v.upper main he r hd)]

theorem log :
    x.X.log (v.node.solve main he r hd) =
      x.X.log (v.grid main he r hd) ++ x.X.log ((v.upper main he r hd).solve main he r hd) := by
  change x.X.log ((v.grid main he r hd).bind (v.next main he r hd v.p.action v.p.kernel)) = _
  rw [Sweep.Port.log_bind]
  rfl

end Section

end GI.LogSquared.Wide.Wire.Cascade
end
