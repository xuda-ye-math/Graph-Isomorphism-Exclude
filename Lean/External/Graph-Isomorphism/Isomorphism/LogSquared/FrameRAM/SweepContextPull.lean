module

public import Isomorphism.LogSquared.FrameRAM.SweepContext

@[expose] public section

/-! # Use the same action, ambient room and book under binders and subgroup cuts -/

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


namespace ContextData

variable (d : ContextData Γ a l p R D)
include d

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    ContextData Δ (a ∘ e) (fun i => l (e i)) (fun i => p (e i))
      (fun i => R (e i)) (fun i => D (e i)) :=
  ⟨Model.Cuts.pull (a := a) (p := p) (l := l) d.cuts inc,
    Model.Ready.pull (a := a) (p := p) (R := R) d.ready inc,d.book.pull inc⟩

theorem current (c : ∀ i, GeneratorCoset (a i).H) :
    ContextData Γ (fun i => (a i).current (c i)) l (fun i => (p i).current (c i))
      (fun i => Model.Room.current (c i) (R i)) (fun i => (D i).current (c i)) :=
  ⟨Model.Cuts.current (a := a) (p := p) (l := l) c d.cuts,
    Model.Ready.current (a := a) (p := p) (R := R) c d.ready,d.book.current c⟩

theorem tail (c : ∀ i, GeneratorCoset (a i).H)
    (K : ∀ i, Subgroup ((a i).ambient (c i))) (s : ∀ i, Seeds (K i)) :
    ContextData Γ (fun i => (a i).tailNode (c i) (K i) (s i)) l
      (fun i => (p i).tail (c i) (K i) (s i))
      (fun i => Model.Room.tail (c i) (K i) (s i) (R i))
      (fun i => (D i).tail (c i) (K i) (s i)) :=
  ⟨Model.Cuts.tail (a := a) (p := p) (l := l) c K s d.cuts,
    Model.Ready.tail (a := a) (p := p) (R := R) c K s d.ready,d.book.tail c K s⟩

end ContextData

end Node

end GI.LogSquared.FrameRAM
end
