module

public import Isomorphism.LogSquared.LeafRAM.Root
public import Isomorphism.LogSquared.CoreRAM.Polynomial

@[expose] public section

/-! # A polynomial restriction and projection from the prime-field root -/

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

def packet := Affine.packet x.act (Affine.Principal.zeroJob x.N)

def output :=
  Driver.frame (Affine.Principal.projection x.last) ++
    header x.last.child.dimension
      (Affine.packet (x.act.comp x.last.embed) (Affine.Principal.zeroJob x.last.child))

theorem layout (h : x.Slots k) :
    x.output = Driver.frame (Affine.Principal.projection x.last) ++ (x.leaf h).body := rfl

theorem narrow : x.last.child.dimension ≤ x.N.dimension := by
  rw [x.last.child.dimension_eq,x.N.dimension_eq]
  exact LinearMap.finrank_le_finrank_of_surjective x.last.onto

theorem data {z : α → Root} (h : Word Γ (fun i => (z i).packet)) :
    Affine.Principal.Recorded Γ (M := fun i => (z i).N)
      (fun i => (z i).act) (fun i => (z i).last) :=
  RecoveryPlay.recorded
    (Affine.Data.read (M := fun i => (z i).N) (u := fun i => (z i).act)
      (x := fun i => Affine.Principal.zeroJob (z i).N) h)
    (fun i => (z i).view) (fun i => (z i).simple) (fun i => (z i).positive)

theorem measured : Polynomial packet output := by
  apply polynomial
  intro α Γ z h
  have w := data (z := z) h
  exact (Fields.frame_word w.project).append (w.child.dimension.put.append w.child.write)

end Root

end GI.LogSquared.Wide.Wire.LeafPlay
end
