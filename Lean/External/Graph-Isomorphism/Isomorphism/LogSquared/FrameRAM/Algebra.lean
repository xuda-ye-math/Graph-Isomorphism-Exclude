module

public import Isomorphism.LogSquared.FrameRAM.Short
public import Isomorphism.SingleExponential.Auxiliary.Basis.Cyclic

@[expose] public section

/-! # Use the same cyclic lists for prime-field unit recovery -/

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

open ExtensionRows
variable (v : Node)

abbrev coeffAlg : Algebra v.Z v.C := Algebra.compHom _ (algebraMap v.Z v.F)
attribute [local instance] coeffAlg
theorem coeffTower : IsScalarTower v.Z v.F v.C :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
theorem oppTower : IsScalarTower v.Z v.Cᵐᵒᵖ v.V :=
  ⟨fun r c x => smul_assoc (algebraMap v.Z v.F r) c x⟩
attribute [local instance] coeffTower oppTower

abbrev scalarBasis := ExtensionRows.tower v.B.field v.B.coeff

theorem scalar_orbit (x : v.V) :
    cyclicRows v.scalarBasis x = expand v.B.field (v.orbit x) := by
  unfold cyclicRows scalarBasis
  change ((List.finRange _).map (ExtensionRows.tower v.B.field v.B.coeff)).map _ = _
  rw [tower_rows]
  simp only [expand,expandRows,orbit,cyclicRows,List.map_flatMap,List.flatMap_map,List.map_map,
    Function.comp_def]
  simp only [cyclicMap_apply,MulOpposite.op_smul,smul_assoc]

theorem Data.primeOrbit (h : Data Γ a) (x : ∀ i, (a i).V)
    (hx : Word Γ (fun i => (a i).put (x i))) :
    Word Γ (fun i => Elimination.rows (a i).tape.tests (cyclicRows (a i).scalarBasis (x i))) :=
  (h.scalar.expand (h.cyclic x hx)).congr fun i =>
    congrArg (Elimination.rows (a i).tape.tests) ((a i).scalar_orbit (x i)).symm

end Node

end GI.LogSquared.FrameRAM
end
