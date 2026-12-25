module

public import Isomorphism.LogSquared.LeafRAM.Field
public import GIReduce.LogSquared.Coordinates.LightChild
public import GIReduce.LogSquared.Coordinates.Coprime

@[expose] public section

/-! # The field, restriction and original slot bounds in one interface -/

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

namespace Root
variable (x : Root)

def reply := Driver.frame x.field ++ x.output

theorem prepare : CoreRAM.Polynomial packet reply := by
  apply CoreRAM.polynomial
  intro α Γ z h
  have w := data (z := z) h
  exact (Fields.frame_word (readField (z := z) h)).append
    ((Fields.frame_word w.project).append (w.child.dimension.put.append w.child.write))

abbrev delta := Module.finrank x.last.child.powerBase.K x.last.child.V

theorem dimensions :
    x.last.embed.range.index ≤ x.N.dimension ∧
    x.rank * x.delta = x.last.child.dimension ∧ x.last.child.dimension ≤ x.N.dimension ∧
    ∏ i, x.width i ≤ x.delta := by
  refine ⟨x.last.index_le,x.chief.scalarDegree_mul,x.narrow,?_⟩
  let _ := x.last.child.dimension_pos_iff.mp x.last.positive
  unfold delta
  rw [x.last.child.powerBase_dimension (x.last.child.commutant_field x.last.simple x.last.positive)]
  exact Native.Row.dimensions (C := x.chief) (Function.Embedding.refl _)

theorem slot_order (i : x.chief.activeSlots) :
    Nat.card (x.chief.movingType i) ∣ Nat.card x.N.action.left.range :=
  (Native.slot_dvd x.chief i).trans x.last.image_dvd

theorem coprime (hp : ¬ x.p ∣ Nat.card x.N.action.left.range) (i : x.chief.activeSlots) :
    ¬ x.p ∣ Nat.card (x.chief.movingType i) :=
  fun h => hp (h.trans (x.slot_order i))

end Root

end GI.LogSquared.Wide.Wire.LeafPlay
end
