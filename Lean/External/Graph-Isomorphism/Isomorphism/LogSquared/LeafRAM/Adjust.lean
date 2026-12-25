module

public import Isomorphism.LogSquared.LeafRAM.Compare

@[expose] public section

/-! # Restoring the vector from an exact, possibly redundant, table answer -/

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

/-- The ambient group is kept throughout, including the kernel of the action
on rows. The returned answer may initially have redundant generators. -/
structure Correction (k : ℕ) (main : GI.CFSG) (c : CoverFacts) (pol : PolarFacts) where
  r : Compare k
  a : r.x.N.Raw
  exact : answers a = (r.matrix main c pol).solutions

namespace Correction

variable {main c pol} (v : Correction k main c pol)

def packet := v.r.withTail (Solvable.reply v.r.x.act v.a)

def result := (adjust v.r.x.D.simple v.r.q v.a).data

def output := Solvable.reply v.r.x.act v.result

theorem good : v.r.q.Good v.result :=
  Boundary.correct (v.r.y main c pol) v.r.q v.a v.exact

theorem projective : answers v.a ⊆ v.r.x.N.projectiveSet v.r.q.source v.r.q.target :=
  v.exact.le.trans (Boundary.bounds (v.r.y main c pol) v.r.q).2

theorem readAnswer {z : α → Correction k main c pol}
    (h : Word Γ (fun i => expanded (z i).r.x.d (z i).packet)) :
    Word Γ (fun i => (z i).output) := by
  obtain ⟨data,l,r,w⟩ := Compare.readBoth main c pol (z := fun i => (z i).r)
    (w := fun i => Solvable.reply (z i).r.x.act (z i).a) h
  exact Affine.Scalar.correction data.data (fun i => (z i).r.x.view)
    (fun i => (z i).r.x.D.simple) (fun i => (z i).r.q) l r
    (fun i => (z i).a) w (fun i => (z i).projective)

theorem measured (k : ℕ) (main : GI.CFSG) (c : CoverFacts) (pol : PolarFacts) :
    Executes (fun v : Correction k main c pol => v.r.x.d) packet output := by
  apply execute
  intro α Γ e h
  exact readAnswer (z := e) h

end Correction

end GI.LogSquared.Wide.Wire.LeafPlay
end
