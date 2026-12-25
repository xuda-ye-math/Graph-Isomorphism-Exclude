module

public import Isomorphism.LogSquared.LeafRAM.Recover

@[expose] public section

/-! # Reading all fourth-power samples directly from a vector -/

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

structure Sample (k : ℕ) where
  x : Leaf k
  v : x.N.V

namespace Sample

variable (r : Sample k)

def packet := Driver.frame r.x.body ++ Elimination.row r.x.N.coords.tests r.v

def values (y : ChiefJob) (v : y.N.V) :=
  fields (List.ofFn fun i : Index y => SampleChart.encode y i (SampleChart.value y i v))

def output := values (r.x.chart main c pol) r.v

theorem all {y : α → ChiefJob} (h : ChartData Γ y) (v : ∀ i, (y i).N.V)
    (hv : Word Γ (fun i => (y i).row (v i))) :
    Word Γ (fun i => values (y i) (v i)) := by
  let n := fun i => (positions (y i)).length
  let inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have lifted := Word.weaken hv inc
  refine Fields.tabulate (n := n)
    (f := fun a j => SampleChart.encode (y a) j (SampleChart.value (y a) j (v a)))
    (columns _ h).count ?_
  exact SampleChart.sample (h.pull _ inc) Sigma.snd (Num.finIndex Γ n) (fun a => v a.1) lifted

theorem measured (k : ℕ) :
    Executes (fun r : Sample k => r.x.d) packet (output main c pol) := by
  apply execute
  intro α Γ z w
  unfold packet at w
  obtain ⟨input,h⟩ := fromFrame main c pol (x := fun i => (z i).x) w
  exact all input (fun i => (z i).v) h

end Sample

end GI.LogSquared.Wide.Wire.LeafPlay
end
