module

public import Isomorphism.LogSquared.LocalRAM.ComparisonInstalled

@[expose] public section

/-! # Specialization of both comparison branches to the origin hierarchy -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Job.Late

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


variable {l w u b m k : ℕ} {x : Wire.Job}
    (fee : ℕ) (r : GI.Tables.Rates) (a : ℕ) (main : GI.CFSG) (A C : Monomial)
    (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (hw : Early.required l ≤ w) (hu : Early.sources l w ≤ u)
    (hf : fee ≤ Cost.workFee x.j k)
    (hs : Hierarchy.comparisonWork r l w a k ≤ b)
    (hc : Hierarchy.comparisonCalls r l w ≤ m)

def origin : Design x (Early.rules l w A C) w u l a b m where
  size := Origin.size x.j w w
  fee := fee
  work := Hierarchy.exponent r w k
  calls := Hierarchy.exponent r w 0
  space := Early.ready x.F A C hw hu
  tables := Hierarchy.atOrigin fee main he r x.hd hf
  pay := by
    have h : k ≤ Hierarchy.exponent r w k :=
      (le_max_right _ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    exact hf.trans (Cost.embed h h)
  width := hs
  count := hc

variable (N : Net.{i} x main (Early.rules l w A C) w u l a b m)
    (h : Stair.Hard x.F x.hd (Early.rules l w A C))
    (z : x.OrdinaryAt l) (hp : 0 < l)
local notation "go" => ordinaryCalls N h z

theorem uses_origin
    (affine : Equation go x.hd z.frame (Cost.workFee x.j b) (Cost.limit x.j m))
    (twice : ∀ v, Equation go x.hd (z.frame.originalFrame v) (Cost.workFee x.j b) (Cost.limit x.j m))
    (regular : Job.pending N h z =
      Hierarchy.assembled fee r a main z A C he hw hu hf go x.hd hp hs hc affine twice) :
    Uses N h z (origin (x := x) fee r a main A C he hw hu hf hs hc) := by
  unfold Uses installed
  rw [regular]
  rfl

end GI.LogSquared.Wide.Wire.Job.Late
end
