module

public import Isomorphism.LogSquared.LeafRAM.Ticket
public import GIReduce.LogSquared.Coordinates.RowDimension

@[expose] public section

/-! # Computing the actual leaf from a positive simple module -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Models
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.LogSquared.CoreRAM
open GI.Vector.Affine.Frame.Chief
open GI.RAM.Quartic.Aligned.Common

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {k : ℕ}
variable (main : GI.CFSG) (c : CoverFacts) (pol : PolarFacts)

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical
open GI.FiniteAlgebra GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Coordinates.Decompose.Effective

open GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Coordinate
open GI.Vector.Coordinates

/-- A prime-field presentation before any restriction. The commuting
field and every intermediate summand are found by the algorithm. -/
structure Root where
  d : ℕ
  p : ℕ
  [prime : Fact p.Prime]
  s : ℕ
  P : Type
  [finite : Fintype P]
  [eqP : DecidableEq P]
  N : GI.Vector.Affine.Frame.{0,0,0} p P d
  act : N.G →* Perm s
  view : Affine.Descent.View N act
  simple : N.action.Simple
  positive : 0 < N.dimension

attribute [instance] Root.prime Root.finite Root.eqP

namespace Root

variable (x : Root)

def path := descend x.N x.simple x.positive

abbrev last := x.path.last

abbrev chief := x.path.series

def width (i : x.chief.activeSlots) := x.chief.refinement.dim (.inl i)

def Slots (k : ℕ) : Prop :=
  ∀ i, Simple.minIndex (x.chief.movingType i) ≤ (x.width i ^ 2)^k

theorem product : ∏ i, x.width i ≤ x.last.child.dimension := by
  let _ := x.last.child.dimension_pos_iff.mp x.last.positive
  have h := Native.Row.dimensions (C := x.chief) (Function.Embedding.refl _)
  exact h.trans (x.last.child.action.weight_le.trans_eq x.last.child.dimension_eq.symm)

def leaf (h : x.Slots k) : Leaf k where
  d := x.d
  p := x.p
  s := x.s
  P := x.P
  N := x.last.child
  act := x.act.comp x.last.embed
  view := x.view.child x.last
  D := x.chief
  settled := last_search x.simple x.positive
  δ := x.last.child.dimension
  e := x.width
  product_le := x.product
  index_le := h

theorem bounded (h : x.Slots k) (hg : GammaHat x.d x.N.G) :
    GammaHat x.d (x.leaf h).N.G :=
  GammaHat.of_injective x.last.embed x.last.faithful hg

end Root

end GI.LogSquared.Wide.Wire.LeafPlay
end
