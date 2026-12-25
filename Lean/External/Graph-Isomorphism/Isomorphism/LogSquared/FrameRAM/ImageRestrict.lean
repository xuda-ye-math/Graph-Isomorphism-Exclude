module

public import Isomorphism.LogSquared.FrameRAM.ImageRoom

@[expose] public section

/-! # Preserve the ambient group through both restrictions of an active comparison -/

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
variable {a : α → Node}

namespace Model
variable {v : Node} (p : v.Model) (c : GeneratorCoset v.H)
    (K : Subgroup (v.ambient c)) (r : Seeds K)

def current : (v.current c).Model :=
  ⟨p.perm,p.faithful,fun g => p.agrees g.val⟩

def tail : (v.tailNode c K r).Model :=
  ⟨p.perm,p.faithful,fun g => p.agrees g.val.val⟩

variable {p} (R : Room p)

def Room.current : Room (p.current c) :=
  ⟨R.host,fun g => R.contains g.val,R.closed,R.solve⟩

def Room.tail : Room (p.tail c K r) :=
  ⟨R.host,fun g => R.contains g.val.val,R.closed,R.solve⟩

variable {p : ∀ i, (a i).Model} {R : ∀ i, Room (p i)}
    {l : ∀ i, List (a i).v.P.I} (c : ∀ i, GeneratorCoset (a i).H)
    (K : ∀ i, Subgroup ((a i).ambient (c i))) (r : ∀ i, Seeds (K i))

theorem Cuts.current (h : Cuts Γ p l) :
    Cuts Γ (a := fun i => (a i).current (c i))
      (fun i => (p i).current (c i)) l := by
  intro β Δ e inc B m g hg
  exact h inc B m g hg

theorem Ready.current (h : Ready Γ R) :
    Ready Γ (a := fun i => (a i).current (c i)) (p := fun i => (p i).current (c i))
      (fun i => Room.current (c i) (R i)) := by
  intro β Δ e inc J _ u hu sub
  exact h inc (J := J) u hu sub

theorem Cuts.tail (h : Cuts Γ p l) :
    Cuts Γ (a := fun i => (a i).tailNode (c i) (K i) (r i))
      (fun i => (p i).tail (c i) (K i) (r i)) l := by
  intro β Δ e inc B m g hg
  exact h inc B m g hg

theorem Ready.tail (h : Ready Γ R) :
    Ready Γ (a := fun i => (a i).tailNode (c i) (K i) (r i))
      (p := fun i => (p i).tail (c i) (K i) (r i))
      (fun i => Room.tail (c i) (K i) (r i) (R i)) := by
  intro β Δ e inc J _ u hu sub
  exact h inc (J := J) u hu sub

end Model

end Node

end GI.LogSquared.FrameRAM
end
