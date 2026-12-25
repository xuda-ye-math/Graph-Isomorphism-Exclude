module

public import Isomorphism.LogSquared.CoordinateRAM.PointStackRankCalls

@[expose] public section

/-! # Identify the native prime action with restriction of scalars before reading the sample -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
namespace StackRead

open GI.FiniteAlgebra.ExtensionRows
variable {p n k : ℕ} [Fact p.Prime] {K V : Type} [Field K] [Algebra (ZMod p) K]
    [AddCommGroup V] [Module K V] (b : Basis (Fin k) (ZMod p) K)
    (c : Basis (Fin n) K V) (v : V)


def code (m : Module (ZMod p) V) (h : letI := m; IsScalarTower (ZMod p) K V) :=
  letI := m
  letI : IsScalarTower (ZMod p) K V := h
  Elimination.row (Coordinates.fromBasis (tower b c)).tests v

theorem uniqueCode (m t : Module (ZMod p) V)
    (hm : letI := m; IsScalarTower (ZMod p) K V)
    (ht : letI := t; IsScalarTower (ZMod p) K V) :
    code b c v m hm = code b c v t ht := by
  obtain rfl := Subsingleton.elim m t
  rfl

theorem restrictCode [m : Module (ZMod p) V] [hm : IsScalarTower (ZMod p) K V] :
    Elimination.row (Coordinates.fromBasis (tower b c)).tests v =
      (letI : Module (ZMod p) V := Module.compHom _ (algebraMap (ZMod p) K)
       letI : IsScalarTower (ZMod p) K V :=
         IsScalarTower.of_algebraMap_smul fun _ _ => rfl
       Elimination.row (Coordinates.fromBasis (tower b c)).tests v) := by
  let t : Module (ZMod p) V := Module.compHom _ (algebraMap (ZMod p) K)
  have ht : letI := t; IsScalarTower (ZMod p) K V := by
    let _ := t
    exact IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact uniqueCode b c v m t hm ht

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
