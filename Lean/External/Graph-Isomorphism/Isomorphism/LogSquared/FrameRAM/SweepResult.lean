module

public import Isomorphism.LogSquared.FrameRAM.SweepAccount
public import Isomorphism.LogSquared.FrameRAM.SweepClose
public import Isomorphism.LogSquared.FrameRAM.SweepEnds

@[expose] public section

/-! # Every nonterminal step reduces to earlier panels and one strict residual call -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower coeffAlg coeffTower oppTower
open GI.RAM.Auxiliary.SingleExponential Support
variable {a : α → Node}

variable {l : ∀ i, List (a i).v.P.I} {ys : ∀ i, List (a i).Y}
    {D : ∀ i, (a i).Book (l i)} {p : ∀ i, (a i).Model} {R : ∀ i, Model.Room (p i)}


variable (main : CFSG) (h : Entry Γ a l) (points : PointsRead Γ a ys)
    (context : ContextData Γ a l p R D)
    (coeff : Nonunit.Visible Γ (fun i => (a i).scalarBasis))
    (scale : Scale Γ a) (large : ∀ i, (a i).z.M < (a i).v.active)
    (down : Below Γ a)
include main h points context coeff scale large down

set_option maxHeartbeats 600000 in
theorem Entry.largeStep (positive : ∀ i, 0 < (a i).v.d) (strict : StrictSolver Γ a) :
    Solved Γ a := by
  obtain ⟨f,w,_⟩ := @Entry.measuredSweep α Γ a l ys D p R main h points context coeff scale large down
  refine h.viaSweep (h.spans scale) (fun i => screens (f i)) points (fun _ => rfl) w ?_
  intro β Δ e inc z _ K s u v y gap
  have c := (context.pull inc).tail z K s
  have q : Equipped Δ u :=
    ⟨fun i => l (e i),fun i => ys (e i),fun i => (p (e i)).tail (z i) (K i) (s i),
      fun i => Model.Room.tail (z i) (K i) (s i) (R (e i)),
      fun i => (D (e i)).tail (z i) (K i) (s i),v,y,c.cuts,c.ready,c.book,coeff.weaken inc⟩
  exact strict inc u q (fun i => (a (e i)).tailProfile (z i) (K i) (s i))
    (fun _ => rfl) (fun i => positive (e i)) (fun i => large (e i)) gap

end Node

end GI.LogSquared.FrameRAM
end
