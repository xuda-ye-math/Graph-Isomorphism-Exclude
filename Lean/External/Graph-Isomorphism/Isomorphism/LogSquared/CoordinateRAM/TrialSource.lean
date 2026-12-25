module

public import Isomorphism.LogSquared.CoordinateRAM.TrialSpace

@[expose] public section

/-! # Express the actual linear branch by the displayed table and its recovered dual basis -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native
open GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical
variable {y : α → ChiefJob} (h : ChartData Γ y)

open GI.RAM.First.Quartic.Inflation.Affine
open ModelPlay

variable (a : ∀ i, (y i).D.activeSlots)
    (ha : Spectral.At Γ (fun i => (y i).D.activeRows) a)
    (f : ∀ i, refineSlot (y i).D (a i) = true)

theorem trialSource (z : ChiefJob) (i : z.D.activeSlots) (ok : refineSlot z.D i = true)
    (tag : (chosenAnswer z.D i ok).2 = .sl) :
    let _ := z.D.factorEq i
    let _ := z.D.fieldEquality
    Recognized.Seed (z.D.movingAut_full i) (sourceLists z.D i z.main) z.covers
      (table z.D i).all (Format.ofTrial (chosenAnswer z.D i ok).1)
      (chosenAnswer z.D i ok).1.val.m (slotSeed z.D i z.covers z.main ok) := by
  let _ := z.D.factorEq i
  let _ := z.D.fieldEquality
  exact Recognized.fromAnswer (z.D.movingAut_full i) (sourceLists z.D i z.main) z.covers
    (table z.D i).all (chosenAnswer z.D i ok)
    (outcome_some z.D i z.covers z.main (chosenSome z.D i ok)) tag

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
