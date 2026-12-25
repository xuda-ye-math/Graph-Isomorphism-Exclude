module

public import Isomorphism.LogSquared.FrameRAM.Rows
public import Isomorphism.LogSquared.FrameRAM.Images

@[expose] public section

/-! # Compute an exact solvable transporter from the charged node data -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Wide.Wire.CoordinatePlay
open PointBoard.Correction

namespace Leaf
variable (s : Leaf)

attribute [local instance] Node.restrict Node.tower dec
variable {b : α → Leaf}
namespace Given
variable (h : Given Γ b)
include h

theorem input : LinearRAM.Input Γ (fun i => (b i).job) := by
  let : ∀ i, Module (b i).a.Z (End (b i).a.F (b i).a.V) :=
    fun i => Module.compHom _ (algebraMap (b i).a.Z (b i).a.F)
  let : ∀ i, IsScalarTower (b i).a.Z (b i).a.F (End (b i).a.F (b i).a.V) :=
    fun _ => IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let c := fun i => (b i).a.B.field
  let B := fun i => (b i).question.basis
  have dim : Num Γ (fun i => (b i).question.dimension) := h.node.n.mul h.node.n
  exact ⟨⟨h.node.field.prime,h.node.degree,expandedWidth c B dim h.node.field.size,
    h.numbered,expandedUnit c B h.node.field.prime dim h.node.field.size,h.matrices⟩,
    h.cyclicRowsWord (fun i => (b i).a.left) h.node.left,
    h.cyclicRowsWord (fun i => (b i).target) h.target⟩

theorem solve : Word Γ (fun i => Solvable.reply (b i).act (b i).result) :=
  reply h.input

end Given

end Leaf

end GI.LogSquared.FrameRAM
end
