module

public import Isomorphism.LogSquared.FrameRAM.ColumnTransport
public import Isomorphism.LogSquared.FrameRAM.Check
public import Isomorphism.SingleExponential.Auxiliary.Basis.View

@[expose] public section

/-! # An extension module with explicit prime coordinates -/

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

structure Plane (p : ℕ) [Fact p.Prime] where
  F : Type
  [field : Field F]
  [finite : Finite F]
  [base : Algebra (ZMod p) F]
  V : Type
  [add : AddCommGroup V]
  [space : Module F V]
  [prime : Module (ZMod p) V]
  [law : IsScalarTower (ZMod p) F V]
  e : ℕ
  n : ℕ
  b : Basis (Fin e) (ZMod p) F
  c : Basis (Fin n) (ZMod p) V

namespace Plane
attribute [instance] field finite base add space prime law
variable {p : ℕ} [Fact p.Prime] (d : Plane p)
abbrev sub := Submodule d.F d.V
abbrev dim := finrank d.F d.V
abbrev put := vector d.c
abbrev store := matrix d.c

instance small : Module.Finite (ZMod p) d.V := Module.Finite.of_basis d.c
instance finiteSpace : Module.Finite d.F d.V := Module.Finite.of_restrictScalars_finite (ZMod p) _ _

theorem degree : finrank (ZMod p) d.F = d.e :=
  (finrank_eq_card_basis d.b).trans (Fintype.card_fin _)
theorem length : finrank (ZMod p) d.V = d.n :=
  (finrank_eq_card_basis d.c).trans (Fintype.card_fin _)
theorem total : d.e * d.dim = d.n := by
  rw [← d.degree,dim,Module.finrank_mul_finrank,d.length]

end Plane

end Node

end GI.LogSquared.FrameRAM
end
