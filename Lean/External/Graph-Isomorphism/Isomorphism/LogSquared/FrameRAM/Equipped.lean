module

public import Isomorphism.LogSquared.FrameRAM.DescentCuts
public import Isomorphism.LogSquared.FrameRAM.DescentRead
public import Isomorphism.LogSquared.FrameRAM.Ring

@[expose] public section

/-! # The inherited input of an active cyclic problem -/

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
open GI.RAM.Auxiliary.SingleExponential
attribute [local instance] coeffAlg coeffTower oppTower

variable {a : α → Node}

def Equipped (Γ : Formula.Context α) (a : α → Node) : Prop :=
  ∃ (l : ∀ i, List (a i).v.P.I) (ys : ∀ i, List (a i).Y) (p : ∀ i, (a i).Model)
    (R : ∀ i, Model.Room (p i)) (D : ∀ i, (a i).Book (l i)),
    Entry Γ a l ∧ PointsRead Γ a ys ∧ Model.Cuts Γ p l ∧ Model.Ready Γ R ∧
      Book.Read Γ D ∧ Nonunit.Visible Γ (fun i => (a i).scalarBasis)

theorem Equipped.pull (h : Equipped Γ a) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Equipped Δ (a ∘ e) := by
  obtain ⟨l,ys,p,R,D,v,w,c,r,d,u⟩ := h
  exact ⟨fun i => l (e i),fun i => ys (e i),fun i => p (e i),fun i => R (e i),
    fun i => D (e i),v.pull inc,w.pull inc,Model.Cuts.pull c inc,
    Model.Ready.pull r inc,d.pull inc,u.weaken inc⟩

end Node

end GI.LogSquared.FrameRAM
end
