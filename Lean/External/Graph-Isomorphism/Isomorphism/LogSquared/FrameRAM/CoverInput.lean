module

public import Isomorphism.LogSquared.FrameRAM.SweepContextPull
public import Isomorphism.LogSquared.FrameRAM.SweepData
public import Isomorphism.LogSquared.FrameRAM.Equipped

@[expose] public section

/-! # Retain every input operation when translating a single right coset -/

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

theorem Equipped.current (u : Equipped Γ a) (z : ∀ i, GeneratorCoset (a i).H)
    (hs : PermList Γ (fun i => (z i).generators.map (a i).act))
    (hr : Scan.Table Γ (fun i => (a i).act (z i).rep)) :
    Equipped Γ (fun i => (a i).current (z i)) := by
  obtain ⟨l,ys,p,R,D,h,points,cuts,ready,book,coeff⟩ := u
  have c : ContextData Γ a l p R D := ⟨cuts,ready,book⟩
  have v := c.current z
  exact ⟨l,ys,fun i => (p i).current (z i),fun i => Model.Room.current (z i) (R i),
    fun i => (D i).current (z i),h.onCurrent z hr hs,points.onCurrent z,
    v.cuts,v.ready,v.book,coeff⟩

end Node

end GI.LogSquared.FrameRAM
end
