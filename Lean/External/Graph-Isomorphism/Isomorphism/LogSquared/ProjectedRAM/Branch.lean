module

public import Isomorphism.LogSquared.ProjectedRAM.Perfect

@[expose] public section

/-! # Splitting the charged solver at its origin test -/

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

variable (main : GI.CFSG)

theorem translation (a : z.N.V) (ha : z.x.origin = some a) :
    z.solve main = .charge z.fee ((z.compare a (z.x.target + a)).bind fun r => .done r.data) := by
  unfold solve Equations.projectedSolve
  split
  · rename_i b hb
    have e := Option.some.inj (hb.symm.trans ha)
    subst b
    rfl
  · rename_i h
    exact (Option.some_ne_none _ (ha.symm.trans h)).elim

variable (hn : z.x.origin = none)

abbrev first := z.x.first z.simple (z.x.origin_none hn)

abbrev tail (a : z.x.Reply ⊕ z.x.Seed) :=
  (Equations.tail (e := z.e) z.x z.T z.B z.A z.fee main z.simple z.bounds z.within
    (congrArg List.length z.gens) (z.x.origin_none hn) a).run

theorem search :
    z.solve main = .charge z.fee (.charge ((z.first hn).rounds + (z.first hn).steps)
      (z.tail main hn (z.first hn).out)) := by
  unfold solve Equations.projectedSolve
  split
  · rename_i _ h
    exact (Option.some_ne_none _ (h.symm.trans hn)).elim
  · rfl

theorem search_log :
    z.port.log (z.solve main) = z.port.log (z.tail main hn (z.first hn).out) := by
  rw [z.search main hn]
  rfl

theorem search_out :
    z.port.output (z.solve main) = z.port.output (z.tail main hn (z.first hn).out) := by
  rw [z.search main hn]
  rfl

end Route

end GI.LogSquared.Wide.Wire.ProjectedPlay
end
