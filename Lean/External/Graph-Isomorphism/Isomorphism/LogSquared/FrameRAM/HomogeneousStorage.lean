module

public import Isomorphism.LogSquared.FrameRAM.HomogeneousCall
public import Isomorphism.LogSquared.FrameRAM.StackStorage
public import Isomorphism.LogSquared.FrameRAM.Ring

@[expose] public section

/-! # Singleton coordinate conversion and faithful scalar coefficients -/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.Auxiliary.SingleExponential.Linearization
open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Blocks.Sections Double.Base
namespace Homogeneous

namespace Call
variable (a : Call)

attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower

abbrev encode := vector (joined a.b)

theorem stored (x : a.V) : a.encode x = a.node.put x :=
  (BasisRAM.singleton_vector (joined a.b) x).symm.trans
    (Stacks.tower_eq (Double.Base.prime a.p) (joined a.b) x)

theorem identity (j : Fin 1) (x : a.V) : a.node.coefficient j x = x := by
  change MulOpposite.op (scalar a.p a.W j) • x = x
  rw [scalar_one,MulOpposite.op_one,one_smul]

theorem faithful : Function.Injective a.node.coeffMap := by
  intro x y e
  apply Subtype.ext
  apply MulOpposite.unop_injective
  apply LinearMap.ext
  intro v
  exact DFunLike.congr_fun (congrArg MulOpposite.unop e) v

end Call
end Homogeneous

end GI.LogSquared.FrameRAM
end
