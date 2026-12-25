module

public import Isomorphism.LogSquared.ProjectedRAM.Branch

@[expose] public section

/-! # The chosen seed uses exactly the marked batch within its room -/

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

variable (main : GI.CFSG) (hn : z.x.origin = none)

variable (w : z.x.Seed)
include hn in
theorem room :
    Equations.Room z.s ((z.source w).orbit main).points.length
      (Equations.rowsBound z.port.j z.e) z.T.gens.length := by
  rw [z.gens]
  exact Equations.room_for_rows (j := z.port.j) (e := z.e)
    (GI.LogSquared.Affine.prepare w z.simple (z.x.origin_none hn) main) z.bounds z.within

theorem seed :
    z.tail main hn (.inr w) = z.perfect main w (z.room main hn w) := rfl

theorem hit (b : z.x.Reply) :
    z.tail main hn (.inl b) = .done b.answer := rfl

theorem translation_log (a : z.N.V) (ha : z.x.origin = some a) :
    z.port.log (z.solve main) = z.port.log (z.compare a (z.x.target + a)) := by
  rw [z.translation main a ha]
  simp only [Sweep.Port.log,events,Query.requests,Query.requests_bind,List.append_nil]

theorem translation_out (a : z.N.V) (ha : z.x.origin = some a) :
    z.port.output (z.solve main) = (z.port.output (z.compare a (z.x.target + a))).data := by
  rw [z.translation main a ha]
  simp only [Sweep.Port.output,Query.run,Query.run_bind]

end Route

end GI.LogSquared.Wide.Wire.ProjectedPlay
end
