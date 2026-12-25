module

public import Isomorphism.LogSquared.LeafRAM.Ambient
public import Isomorphism.LogSquared.LeafRAM.Projected

@[expose] public section

/-! # A uniform bit program recovering all the separating projections -/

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

theorem coordinates_read {y : α → ChiefJob} (h : ChartData Γ y)
    (v : ∀ b, (y b).N.Fourth) (hv : Word Γ (fun b => ambient (y b) (v b))) :
    Word Γ (fun b => coordinates (y b) (v b)) := by
  let n := fun b => (positions (y b)).length
  let inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  refine Fields.tabulate (n := n)
    (f := fun b i => SampleChart.encode (y b) i ((rowProjection (y b) i).q (v b)))
    (columns _ h).count ?_
  have w := Word.weaken hv inc
  exact projection (h.pull _ inc) Sigma.snd (Num.finIndex Γ n) (fun z => v z.1) w

structure Projection (k : ℕ) where
  x : Leaf k
  v : x.N.Fourth

namespace Projection

variable (r : Projection k)

def packet := Driver.frame r.x.body ++ ambient (r.x.chart main c pol) r.v

def output := coordinates (r.x.chart main c pol) r.v

theorem measured (k : ℕ) :
    Executes (fun r : Projection k => r.x.d) (packet main c pol) (output main c pol) := by
  apply execute
  intro α Γ r h
  unfold packet at h
  obtain ⟨data,tail⟩ := fromFrame main c pol (x := fun b => (r b).x) h
  exact coordinates_read data (fun b => (r b).v) tail

end Projection

end GI.LogSquared.Wide.Wire.LeafPlay
end
