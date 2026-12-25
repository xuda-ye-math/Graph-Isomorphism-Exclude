module

public import Isomorphism.LogSquared.LocalRAM.SweepSeed
public import GIReduce.Bound.LogSquared.Hierarchy.Pending

@[expose] public section

/-! # The assembled network uses precisely the same initial dialogue -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Sweep

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open Bilateral
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.RAM.Quartic.Aligned.Common
open GI.Bound GI.Tasks GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
universe i

namespace Station

variable {e w u b p q : ℕ} {y : Wire.Job}
    (fee : ℕ) (r : GI.Tables.Rates) (main : GI.CFSG) (A C : Monomial)
    (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (hw : Early.required e ≤ w) (hu : Early.sources e w ≤ u)
    (hf : fee ≤ Cost.workFee y.j b)
    (f : Inputs y.F (Early.rules e w A C) w u)
    (script : Limited y.F (Early.rules e w A C) w u → Script)

def origin : Station y e where
  c := Early.rules e w A C
  w := w
  u := u
  N := Origin.size y.j w w
  work := Cost.workFee y.j (Hierarchy.exponent r w b)
  calls := Cost.limit y.j (Hierarchy.exponent r w 0)
  space := Early.ready y.F A C hw hu
  tables := Hierarchy.atOrigin fee main he r y.hd hf
  fee := fee
  f := f
  script := script

variable (a : ℕ) (z : y.OrdinaryAt e) {X : Tariff.Auxiliary.{i}}
    (go : Respond y.F e X (Early.rules e w A C) w u (.inl z))
    (hp : 0 < e) (hs : Hierarchy.comparisonWork r e w a b ≤ p)
    (hc : Hierarchy.comparisonCalls r e w ≤ q)
    (affine : Equation go y.hd z.frame (Cost.workFee y.j p) (Cost.limit y.j q))
    (twice : ∀ v, Equation go y.hd (z.frame.originalFrame v) (Cost.workFee y.j p) (Cost.limit y.j q))

theorem assembled (late : Long) (v : (Wire.Job.asInput z).Pair) :
    let firstCall := (Hierarchy.assembled fee r a main z A C he hw hu hf go y.hd hp
      hs hc affine twice).first v
    ((origin (y := y) fee r main A C he hw hu hf f script).seeds main late).short
      (row z v) (firstCall.body.run f) (events firstCall.body f script) :=
  (origin (y := y) fee r main A C he hw hu hf f script).actual main late z v

end Station

end GI.LogSquared.Wide.Wire.Sweep
end
