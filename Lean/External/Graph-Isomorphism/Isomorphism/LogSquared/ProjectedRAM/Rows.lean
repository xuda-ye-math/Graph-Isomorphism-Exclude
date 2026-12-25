module

public import Isomorphism.LogSquared.ProjectedRAM.Cells

@[expose] public section

/-! # An accurate batch always goes through the same comparison service -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ProjectedPlay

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

namespace Route
variable (z : Route)

variable (main : GI.CFSG) (w : z.x.Seed)

variable (room : Equations.Room z.s ((z.source w).orbit main).points.length
    (Equations.rowsBound z.port.j z.e) z.T.gens.length)

abbrev perfect := Equations.perfect (z.rows main w) z.T z.B z.A z.fee room

abbrev last (hv : z.Valid) :=
  (z.A (z.table main w hv) (Equations.table_size (z.rows main w) z.T
    (z.grid main w) (z.accepted main w hv) room)).body

theorem last_eq (hv : z.Valid) :
    Equations.solveRows (z.rows main w) z.T (z.grid main w) room z.A z.fee =
      .charge z.fee (z.last main w room hv) := by
  unfold Equations.solveRows
  erw [dite_eq_left (z.accepted main w hv)]
  rfl

theorem perfect_log (hv : z.Valid) :
    z.port.log (z.perfect main w room) =
      z.port.log (z.batch main w) ++ z.port.log (z.last main w room hv) := by
  unfold Sweep.Port.log events perfect Equations.perfect
  erw [Query.requests_bind,z.last_eq main w room hv,List.flatMap_append]
  rfl

theorem perfect_out (hv : z.Valid) :
    z.port.output (z.perfect main w room) = z.port.output (z.last main w room hv) := by
  unfold Sweep.Port.output perfect Equations.perfect
  erw [Query.run_bind,z.last_eq main w room hv]
  rfl

end Route

end GI.LogSquared.Wide.Wire.ProjectedPlay
end
