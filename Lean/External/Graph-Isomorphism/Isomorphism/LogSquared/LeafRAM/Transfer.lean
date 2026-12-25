module

public import Isomorphism.LogSquared.LeafRAM.Crossing

@[expose] public section

/-! # One program for the transition maps between all refined labels -/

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

def Sends (y : ChiefJob) (i j : Index y) (g : y.N.G) : Prop :=
  (CoordinatePlay.family y).labels.act (atRow y i) g = atRow y j

def crossed (y : ChiefJob) (i j : Index y) (g : y.N.G) (hg : Sends y i j g)
    (v : rowSpace y i) :=
  SampleChart.encode y j ((CoordinatePlay.family y).transport g hg v)

set_option genSizeOf false
structure Direction (y : ChiefJob) where
  i : Index y
  j : Index y
  g : y.N.G
  sends : Sends y i j g
  v : rowSpace y i

/-- A promised transition. The input contains the two row numbers, an
element of the given permutation action and a vector of the first row.
The witness that the element sends the first label to the second is erased. -/
structure Arrow (k : ℕ) (main : GI.CFSG) (c : CoverFacts) (pol : PolarFacts) where
  x : Leaf k
  u : Direction (x.chart main c pol)

namespace Arrow
variable {main : GI.CFSG} {c : CoverFacts} {pol : PolarFacts}
    (r : Arrow k main c pol)

abbrev site := r.x.chart main c pol

def packet :=
  Driver.frame r.x.body ++ header r.u.i.val (header r.u.j.val
    (Driver.frame ((Codec.permutation r.x.s).put (r.site.act r.u.g)) ++
      SampleChart.encode r.site r.u.i r.u.v))

def output := crossed r.site r.u.i r.u.j r.u.g r.u.sends r.u.v

variable (main : GI.CFSG) (c : CoverFacts) (pol : PolarFacts) (k : ℕ)

theorem measured :
    Executes (fun r : Arrow k main c pol => r.x.d) packet output := by
  apply execute
  intro α Γ r h
  unfold packet at h
  obtain ⟨data,tail⟩ := fromFrame main c pol (x := fun b => (r b).x) h
  unfold header at tail
  obtain ⟨hi,s⟩ := readNat tail
  obtain ⟨hj,t⟩ := readNat s
  obtain ⟨perm,vector⟩ := Fields.split t
  exact crossWord data (fun b => (r b).u.i) (fun b => (r b).u.j) hi hj
    (fun b => (r b).u.g) perm (fun b => (r b).u.sends) (fun b => (r b).u.v) vector

end Arrow

end GI.LogSquared.Wide.Wire.LeafPlay
end
