module

public import Isomorphism.LogSquared.FrameRAM.StackView

@[expose] public section

/-! # The array and recursive scalar restrictions yield identical serialized vectors -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.LogSquared.Wide.Wire.CoordinatePlay
open scoped GI.LogSquared.Positions.Mixed.Stack
namespace Stacks

theorem tower_eq {p e n : ℕ} [Fact p.Prime] {K V : Type}
    [Field K] [Algebra (ZMod p) K] [AddCommGroup V] [Module K V]
    [m : Module (ZMod p) V] [IsScalarTower (ZMod p) K V]
    (b : Basis (Fin e) (ZMod p) K) (f : Basis (Fin n) K V) (x : V) :
    vector (ExtensionRows.tower b f) x =
      (letI := Module.compHom V (algebraMap (ZMod p) K)
       letI := IsScalarTower.of_compHom (ZMod p) K V
       vector (ExtensionRows.tower b f) x) := by
  have eq : m = Module.compHom V (algebraMap (ZMod p) K) := Subsingleton.elim _ _
  subst m
  rfl

namespace Call
attribute [local instance] Node.restrict Node.tower
theorem stored (a : Call) (x : a.V) : a.encode x = a.node.put x :=
  tower_eq a.b (basis a.K a.n a.r) x

end Call
end Stacks

end GI.LogSquared.FrameRAM
end
