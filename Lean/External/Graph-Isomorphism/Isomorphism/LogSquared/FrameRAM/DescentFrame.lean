module

public import Isomorphism.LogSquared.FrameRAM.DescentLetters

@[expose] public section

/-! # Frame stabilizers agree with the parent after lifting -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
open GI.LogSquared.Positions GI.Service
namespace Sheet
variable {b : Sheet} {x : b.Mark}

namespace Descent
variable (c : Descent x) {p : b.node.Model}

open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead GI.LogSquared.Models
variable (p : b.node.Model)

abbrev larger (y : (c.child p).axes.Frame) : b.node.axes.Frame :=
  (y.1.map (c.vector p),y.2.map (c.form p))


variable (a : b.node.H) (g : c.q.H)
    (e : b.outside a = c.q.incl g)
include e

theorem at_vector (v : (c.child p).axes.Vectors) :
    a ∈ b.node.axes.atVector (c.vector p v) ↔ g ∈ (c.child p).axes.atVector v := by
  let i : (b.node.v.P.without b.B).I := v.1
  exact iff_of_eq (congrArg (fun z : b.node.RemainingGroup b.B =>
    (b.node.v.P.L.act i.val).act (z.1 i) v.2 = v.2) e)

theorem at_form (v : (c.child p).axes.Forms) :
    a ∈ b.node.axes.atForm (c.form p v) ↔ g ∈ (c.child p).axes.atForm v := by
  have t : b.outside a⁻¹ = c.q.incl g⁻¹ := by rw [map_inv,map_inv,e]; rfl
  let i : (b.node.v.P.without b.B).I := v.1
  have f : (b.node.axes.action i.val).act a⁻¹ =
      ((c.child p).axes.action v.1).act g⁻¹ :=
    congrArg (fun z : b.node.RemainingGroup b.B => (b.node.v.P.L.act i.val).act (z.1 i)) t
  change ((b.node.axes.action i.val).act a⁻¹).dualMap (c.form p v).2 = _ ↔ _
  erw [f]
  rfl

end Descent

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
