module

public import Isomorphism.LogSquared.RelativeRAM.Series.Matrix

@[expose] public section

/-! # The final recursive call receives a compressed parent matrix -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCascade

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

namespace Section
variable {x : Fiber} (v : Section x)

variable (main : GI.CFSG) (he : max GI.LogSquared.Models.orderPower 32 ≤ x.X.w+1)
    (r : Rates) (hd : 5 ≤ x.X.d)

theorem grid_small :
    SmallCells x.s (x.X.output (v.grid main he r hd)) := by
  have prices := Series.callReserve x.fee r (minimum x)
  have seen := VisibleTable.visit_trace x.D x.h x.fee x.X.f v.ρ x.hi main he r hd x.hk v.K v.fixed v.narrow.1
    (v.next main he r hd) v.kernel v.M prices (capacity x) v.rows (max_le_iff.mp v.cut).1
    (VisibleTable.metered x.D x.h x.fee x.X.f x.hi main he r hd x.hk v.tail (v.fixed.trans v.K.chief.strict.le) v.narrow.2
      prices (capacity x) (max_le_iff.mp v.cut).2 x.env) x.env
  apply Series.matrix_short x.X.f (v.align main he r hd)
  intro a b
  unfold align VisibleTable.align
  cases transporter x.D.base v.p.action a b with
  | none => exact fun _ h => by contradiction
  | some z => exact (seen a z.rep).2.1

theorem grid_legal :
    x.Legal v.p.action (x.X.output (v.grid main he r hd)) := by
  have prices := Series.callReserve x.fee r (minimum x)
  have seen := VisibleTable.visit_trace x.D x.h x.fee x.X.f v.ρ x.hi main he r hd x.hk v.K v.fixed v.narrow.1
    (v.next main he r hd) v.kernel v.M prices (capacity x) v.rows (max_le_iff.mp v.cut).1
    (VisibleTable.metered x.D x.h x.fee x.X.f x.hi main he r hd x.hk v.tail (v.fixed.trans v.K.chief.strict.le) v.narrow.2
      prices (capacity x) (max_le_iff.mp v.cut).2 x.env) x.env
  have ht := VisibleTable.align_trace x.D x.fee x.X.f v.p.layer _ seen
  have e := Series.matrix_exact x.X.f (v.align main he r hd) (v.p.layer.table (entries v.M))
    (fun a b => (ht a b).2.2 v.legal) (fun q _ => x.good q)
  unfold Fiber.Legal Row.Rows Sweep.Port.output grid
  erw [e]
  exact ⟨v.p.layer.compatible v.legal.1,v.legal.2.layer v.p.layer (v.fixed.trans v.kernel)⟩

def upper :=
  v.follow v.p.action v.p.kernel (x.X.output (v.grid main he r hd))
    (v.p.count_pos v.pos) (v.p.count_le.trans v.rows) (v.grid_legal main he r hd)

theorem upper_ok : Descends v.node (v.upper main he r hd) :=
  v.shorter _ _ _ _ _ (v.grid_legal main he r hd) (v.grid_small main he r hd)

def calls : List Call :=
  v.matrixCalls main he r hd ++ [child main he r hd (v.upper main he r hd)]

theorem log :
    x.X.log (v.node.solve main he r hd) =
      x.X.log (v.grid main he r hd) ++ x.X.log ((v.upper main he r hd).solve main he r hd) := by
  change x.X.log ((v.grid main he r hd).bind (v.next main he r hd v.p.action v.p.kernel)) = _
  rw [Sweep.Port.log_bind]
  rfl

end Section

end GI.LogSquared.Wide.Wire.RelativeCascade
end
