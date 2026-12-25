module

public import Isomorphism.LogSquared.FrameRAM.PlaneCoordinates
public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryMatrixLift

@[expose] public section

/-! # The prime-coordinate inclusion of field-linear endomorphisms -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Positions GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.ShortRead
namespace Plane
open Summand.Assembly.Primary.Operators
open GI.FiniteAlgebra.Dispatch
variable {p : ℕ} [Fact p.Prime] (d : Plane p)

abbrev maps := End d.F d.V
abbrev entries := (d.basis.linearMap d.basis).reindex finProdFinEquiv
abbrev opRows := ExtensionRows.tower d.b d.entries

def includeMap : d.maps →ₗ[ZMod p] End (ZMod p) d.V where
  toFun x := x.restrictScalars (ZMod p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem included : Function.Injective d.includeMap :=
  fun _ _ h => LinearMap.ext fun x => DFunLike.congr_fun h x

section
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}

theorem atom (b : Basis (Fin n) F V) (j k : Fin n) (x : V) :
    b.linearMap b (j,k) x = b.equivFun x k • b j := by
  suffices h : b.linearMap b (j,k) = (b.coord k).smulRight (b j) from
    DFunLike.congr_fun h x
  apply b.ext
  intro i
  rw [Basis.linearMap_apply_apply,LinearMap.smulRight_apply,Basis.coord_apply,Basis.repr_self]
  simp [Finsupp.single_apply,eq_comm]

end

theorem evalOp (i : Fin (d.width*d.width)) (k : Fin d.e) (x : d.V) :
    d.opRows (finProdFinEquiv (i,k)) x = d.b k •
      (d.basis.equivFun x (finProdFinEquiv.symm i).2 • d.basis (finProdFinEquiv.symm i).1) := by
  rw [opRows,ExtensionRows.tower_apply,LinearMap.smul_apply,entries,Basis.reindex_apply]
  exact congrArg (d.b k • ·) (atom d.basis _ _ x)
end Plane

end Node

end GI.LogSquared.FrameRAM
end
