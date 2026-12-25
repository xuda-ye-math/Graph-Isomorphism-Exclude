module

public import Isomorphism.LogSquared.CoordinateRAM.PointTensorList
public import Isomorphism.LogSquared.CoordinateRAM.FirstUnits

@[expose] public section

/-! # Identify the native ordered basis with the measured quotient columns -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.LogSquared.Classical.Twist.Data GI.FiniteAlgebra Module
open GI.Vector.Coordinates.Decompose.Effective GI.Vector.Affine
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace SampleChart
open GI.LogSquared.Models GI.Vector.Coordinates
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}
    [Nontrivial N.V] [DecidableEq P] (C : N.Chief) (c : CoverFacts) (main : GI.CFSG)
    (a : (joined C c main).I)

omit [DecidableEq P] in
theorem extended (M : Frame.{0,0} p P d) (j : Decompose.Effective.Four M.ambientIndex) :
    M.fourthExtension (M.ambientFourthBasis j) =
      fourBasis (M.ambientBasis.baseChange M.powerBase.K) j := by
  rcases j with ⟨⟨i,j⟩,k,l⟩
  simp only [Frame.fourthExtension,Frame.ambientFourthBasis,fourBasis,Basis.tensorProduct_apply,
    fourth,TensorProduct.congr_tmul,TensorProduct.lid_symm_apply,Basis.baseChange_apply]

theorem projected :
    Pivots.projected (N.ambientBasis.baseChange N.powerBase.K) ((joined C c main).q a) =
      (joinedColumns C c main a).coords.gens := by
  refine (congrArg (List.map ((joined C c main).q a))
    (fourthList (N.ambientBasis.baseChange N.powerBase.K))).trans ?_
  refine List.map_map.trans ?_
  exact List.map_congr_left (l := N.fourthRows)
    (f := ⇑((joined C c main).q a) ∘ ⇑(fourBasis (N.ambientBasis.baseChange N.powerBase.K)))
    (g := (joinedColumns C c main a).image)
    (fun j _ => congrArg ((joined C c main).q a) (extended N j).symm)

theorem basisRows :
    (Coordinates.fromBasis (basisAt C c main a)).gens =
      (Coordinates.fromBasis (joinedColumns C c main a).quotientBasis).gens := by
  have h := Pivots.projected_spans (N.ambientBasis.baseChange N.powerBase.K)
    ((joined C c main).q a) ((joined C c main).onto a)
  exact (suffix _ h).trans ((congrArg (ExtensionRows.select N.powerBase.K)
    (projected C c main a)).trans (ExtensionRows.basis_gens (K := N.powerBase.K)
      (joinedColumns C c main a).coords).symm)

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
