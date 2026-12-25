module

public import Isomorphism.LogSquared.LeafRAM.Bounds

@[expose] public section

/-! # Building the entire corrected table from two original vectors -/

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

structure Compare (k : ℕ) where
  x : Leaf k
  q : x.N.VectorPair

namespace Compare

variable (r : Compare k)

abbrev y := r.x.chart main c pol

abbrev line := Elimination.row r.x.N.coords.tests

def withTail (w : Bits) :=
  Driver.frame r.x.body ++ (Driver.frame (r.line r.q.source) ++
    (Driver.frame (r.line r.q.target) ++ w))

def packet := r.withTail []

def matrix := (r.y main c pol).input r.q

def output :=
  (TablePacket.display r.x.act r.x.N.gens (r.matrix main c pol)).encode

theorem readBoth {z : α → Compare k} {w : α → Bits}
    (h : Word Γ (fun i => expanded (z i).x.d ((z i).withTail (w i)))) :
    ChartData Γ (fun i => (z i).y main c pol) ∧
    Word Γ (fun i => (z i).line (z i).q.source) ∧
    Word Γ (fun i => (z i).line (z i).q.target) ∧ Word Γ w := by
  unfold withTail at h
  obtain ⟨data,t⟩ := fromFrame main c pol (x := fun i => (z i).x) h
  obtain ⟨left,t⟩ := Fields.split t
  obtain ⟨right,t⟩ := Fields.split t
  exact ⟨data,left,right,t⟩

theorem readTable (render : RecoveryPlay.Renders) {z : α → Compare k}
    (h : Word Γ (fun i => expanded (z i).x.d (z i).packet)) :
    Word Γ (fun i => (z i).output main c pol) := by
  obtain ⟨data,l,r,_⟩ := readBoth main c pol (z := z) (w := fun _ => []) h
  exact (render (fun i => (z i).y main c pol) data (fun i => (z i).q) l r).display
    data.data.degree data.data.perms

theorem measured (render : RecoveryPlay.Renders) (k : ℕ) :
    Executes (fun r : Compare k => r.x.d) packet (output main c pol) := by
  apply execute
  intro α Γ e h
  exact readTable main c pol render (z := e) h

end Compare

end GI.LogSquared.Wide.Wire.LeafPlay
end
