module

public import Isomorphism.LogSquared.FrameRAM.DescentEntry

@[expose] public section

/-! # Forget only the proof that the named coordinate survives -/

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

abbrev vector (y : (c.child p).axes.Vectors) : b.node.axes.Vectors := ⟨y.1.val,y.2⟩
abbrev form (y : (c.child p).axes.Forms) : b.node.axes.Forms := ⟨y.1.val,y.2⟩

theorem vector_injective : Function.Injective (c.vector p) := by
  rintro ⟨⟨i,hi⟩,y⟩ ⟨⟨j,hj⟩,z⟩ e
  cases e
  rfl

theorem form_injective : Function.Injective (c.form p) := by
  rintro ⟨⟨i,hi⟩,y⟩ ⟨⟨j,hj⟩,z⟩ e
  cases e
  rfl

theorem vector_mem (y : b.node.axes.Vectors) : y ∈ Set.range (c.vector p) ↔ y.1 ∉ b.B := by
  constructor
  · rintro ⟨z,rfl⟩
    exact z.1.property
  exact fun e => ⟨⟨⟨y.1,e⟩,y.2⟩,rfl⟩

theorem form_mem (y : b.node.axes.Forms) : y ∈ Set.range (c.form p) ↔ y.1 ∉ b.B := by
  constructor
  · rintro ⟨z,rfl⟩
    exact z.1.property
  exact fun e => ⟨⟨⟨y.1,e⟩,y.2⟩,rfl⟩

end Descent

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
