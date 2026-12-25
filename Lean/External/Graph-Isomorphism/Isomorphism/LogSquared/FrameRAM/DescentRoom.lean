module

public import Isomorphism.LogSquared.FrameRAM.DescentPad

@[expose] public section

/-! # A host subgroup and a uniform intersection service for every descendant -/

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

def room (R : Model.Room p) : Model.Room (c.model p) where
  host := R.host.comap (b.node.pad b.B)
  contains g := allowed x R (c.inside g)
  closed C g h := by
    change b.node.pad b.B (Model.clip (v := c.child p) C g) ∈ R.host
    rw [c.pad_clip]
    exact R.closed _ _ h
  solve u hu sub := R.solve ((b.node.pad b.B).comp u) ((b.node.pad_injective b.B).comp hu) sub


variable {b : α → Sheet} {l : ∀ i, List (b i).node.v.P.I} {x : ∀ i, (b i).Mark}
    {p : ∀ i, (b i).node.Model} (c : ∀ i, Descent (x i))
    {R : ∀ i, Model.Room (p i)} {D : ∀ i, (b i).node.Book (l i)}
    {w : ∀ i, (b i).Hit} {t : ∀ i, (b i).group} {ys : ∀ i, List (b i).node.Y}

theorem ready (h : Model.Ready Γ R) :
    Model.Ready Γ (a := fun i => (c i).child (p i)) (p := fun i => (c i).model (p i))
      (fun i => (c i).room (R i)) := by
  intro β Δ e inc J _ u hu sub
  exact h inc (J := J) (fun i => ((b (e i)).node.pad (b (e i)).B).comp (u i))
    (fun i => ((b (e i)).node.pad_injective (b (e i)).B).comp (hu i)) sub

end Descent

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
