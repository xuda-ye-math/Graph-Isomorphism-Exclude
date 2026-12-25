module

public import Isomorphism.LogSquared.FrameRAM.Given

@[expose] public section

/-! # Expand one vector into its scalar-restricted rank-one maps -/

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

theorem single (x : ∀ i, (b i).a.V) (hx : Word Γ (fun i => (b i).a.put (x i))) :
    Word Γ (fun i => (b i).job.rows (expandRows
      (V := End (b i).a.F (b i).a.V) (Coordinates.readBasis (b i).a.B.field).gens
      ((List.finRange (b i).a.B.n).map (rankOne (b i).a.B.space (x i))))) := by
  let : ∀ i, Module (b i).a.Z (End (b i).a.F (b i).a.V) :=
    fun i => Module.compHom _ (algebraMap (b i).a.Z (b i).a.F)
  let : ∀ i, IsScalarTower (b i).a.Z (b i).a.F (End (b i).a.F (b i).a.V) :=
    fun _ => IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let c := fun i => (b i).a.B.field
  let v := fun i => (b i).a.B.space
  let B := fun i => unitsBasis (v i)
  let S := fun i => rankOne (v i) (x i)
  have read : ValueAccess c v Γ x := by
    intro β Δ e inc j hj
    exact TowerReduction.extract (fun i => v (e i)) (h.node.field.size.weaken inc)
      (fun i => x (e i)) (hx.weaken inc) j hj
  have r : Coefficients c B Γ S :=
    digits c B h.node.field S (unitRows c v h.node.field h.node.n x read)
  exact rowWord c B h.node.n (h.node.n.mul h.node.n) h.node.field.size S r

end Given

end Leaf

end GI.LogSquared.FrameRAM
end
