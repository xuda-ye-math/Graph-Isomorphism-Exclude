module

public import Isomorphism.LogSquared.FrameRAM.PlaneCoordinates
public import Isomorphism.LogSquared.LightRAM.RowReduce
public import GIReduce.LogSquared.Positions.TreeDualImageBudget

@[expose] public section

/-! # Change the field, keeping a numbered basis in every coordinate -/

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
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {d : Plane p}

structure Extension (d : Plane p) where
  E : Type
  [field : Field E]
  [finite : Finite E]
  [base : Algebra (ZMod p) E]
  [incl : Algebra d.F E]
  [tower : IsScalarTower (ZMod p) d.F E]
  m : ℕ
  b : Basis (Fin m) (ZMod p) E

namespace Extension
attribute [instance] field finite base incl tower
variable (e : d.Extension)
abbrev degree := finrank d.F e.E
abbrev W := TensorProduct d.F e.E d.V
abbrev axesE := d.basis.baseChange e.E
abbrev embed := IsScalarTower.toAlgHom (ZMod p) d.F e.E

def space : Plane p where
  F := e.E
  V := e.W
  e := e.m
  n := d.width * e.m
  b := e.b
  c := ExtensionRows.tower e.b e.axesE

def send : d.V →ₗ[ZMod p] e.W where
  toFun x := (1 : e.E) ⊗ₜ[d.F] x
  map_add' x y := TensorProduct.tmul_add _ _ _
  map_smul' a x := by
    rw [← IsScalarTower.algebraMap_smul d.F a x,TensorProduct.tmul_smul]
    change algebraMap (ZMod p) d.F a • ((1 : e.E) ⊗ₜ[d.F] x) = a • _
    rw [IsScalarTower.algebraMap_smul]

theorem size : e.space.n = e.degree * d.n := by
  have he : finrank (ZMod p) e.E = e.m :=
    (finrank_eq_card_basis e.b).trans (Fintype.card_fin _)
  change d.width * e.m = e.degree * d.n
  rw [d.dimension,← d.total,← d.degree,← he,← Module.finrank_mul_finrank (ZMod p) d.F e.E]
  unfold degree dim
  ac_rfl

end Extension
end Plane

end Node

end GI.LogSquared.FrameRAM
end
