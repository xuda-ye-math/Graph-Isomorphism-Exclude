module

public import Isomorphism.LogSquared.FrameRAM.MovesStability
public import Isomorphism.LogSquared.FrameRAM.MovesCut
public import Isomorphism.LogSquared.FrameRAM.PlaneQuotient
public import Isomorphism.SingleExponential.Auxiliary.Basis.Factor

@[expose] public section

/-! # Invariant subspaces with concrete ambient rows -/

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
open GI.Service GI.RAM.ShortRead GI.RAM.Auxiliary.SingleExponential
open GI.Vector.Affine GI.RAM.First.Quartic.Inflation.Affine
namespace Moves
open BasisRAM GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
variable {p : ℕ} [Fact p.Prime] (a : Moves p)

structure Space (a : Moves p) where
  U : Submodule (ZMod p) a.V
  kept : a.Keeps U
  rows : List a.V
  spans : rowSpan (ZMod p) rows = U

def whole : a.Space where
  U := ⊤
  kept e _ := by rw [Submodule.map_top];exact LinearMap.range_eq_top.mpr e.surjective
  rows := (BasisRAM.axes a.b).gens
  spans := (BasisRAM.axes a.b).spans

def zero : a.Space where
  U := ⊥
  kept _ _ := Submodule.map_bot _
  rows := []
  spans := by simp [rowSpan]

variable {a : Moves p} (u : a.Space)
abbrev Space.basis := explicitBasis a.b u.U u.rows u.spans
def Space.restrict (e : a.V ≃ₗ[ZMod p] a.V) (he : e ∈ a.steps) :=
  e.ofSubmodules u.U u.U (u.kept e he)
def Space.inside : Moves p where
  V := u.U
  n := u.basis.1
  b := u.basis.2
  steps := a.steps.pmap u.restrict (fun _ h => h)

def Space.reduce (e : a.V ≃ₗ[ZMod p] a.V) (he : e ∈ a.steps) :=
  Submodule.Quotient.equiv u.U u.U e (u.kept e he)
def Space.up : Moves p where
  V := a.V ⧸ u.U
  n := (GI.Auxiliary.Radical.Space.basis a.b u.rows u.spans).1
  b := FactorSpace.basis a.b u.rows u.spans
  steps := a.steps.pmap u.reduce (fun _ h => h)

abbrev Space.rep := FactorSpace.sectionMap a.b u.rows u.spans
theorem Space.sectionRight (x : u.up.V) : u.U.mkQ (u.rep x) = x :=
  GI.Auxiliary.Radical.Space.right a.b u.rows u.spans x
end Moves

end Node

end GI.LogSquared.FrameRAM
end
