module

public import Isomorphism.LogSquared.StairRAM.Cutoff
public import Isomorphism.First.Quartic.First.Linear.Engine.Program
public import Isomorphism.First.Quartic.Ordinary.Primitive.Route
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Solver

@[expose] public section

/-!
# Reading the endpoint at the squared-logarithm threshold

The scale arrives in the first header. No exponential budget is
requested from this phase, even when the last affordable slice is
the initial one.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Scan

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Layer
open GI.Quartic.Large.Linear.Engine

variable {α : Type} {Γ : Context α} {x : α → Sample}
    (h : Given Γ x .logSquared)

theorem given (x : α → Sample) (hd : Num Γ (fun i => (x i).d))
    (hw : Word Γ (fun i => (x i).j.payload.encode))
    (hp : Num Γ (fun i => (Scales.mk (x i).d).P)) : Given Γ x .logSquared := by
  have hm : Num Γ (fun i => (x i).t.measure) :=
    (Num.const _ 16).add (single_packet (x := x) hw).length
  exact ⟨hd,hw,hp,hp.mul (Cap.fixed_power hm 26)⟩

abbrev path (z : Sample) := Stair.route (whole z.j) z.hd

include h

theorem goal : At Γ x (fun i => (whole (x i).j).goal (x i).hd) := Primitive.top h

theorem endpoint : At Γ x (fun i => (path (x i)).last) :=
  (traversal First.Quartic.Inflation.Solvable.solver).endpoint
    (phase := .logSquared) (fun i => path (x i)) h (Primitive.start h) (goal h)
    (fun i => ⟨(whole (x i).j).full,rfl⟩)

theorem upper : Num Γ (fun i => Stair.upper (whole (x i).j) (x i).hd) :=
  Order.logOrder h (endpoint h) (fun i => (path (x i)).ascending)

end GI.LogSquared.Wide.Wire.Scan
end
