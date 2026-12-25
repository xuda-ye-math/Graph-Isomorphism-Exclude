module

public import Isomorphism.LogSquared.CoordinateRAM.FormInputs

@[expose] public section

/-! # Pair two arbitrary covectors in the recovered frame -/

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


open GI.LogSquared.Classical.Twist.Data Module
abbrev SlotDual (z : ChiefJob) (a : z.D.activeSlots) :=
  Dual z.N.powerBase.K (Fourth z.N.powerBase.K (z.D.movingSpace a))

def readsForm (y : α → ChiefJob) (a : ∀ b, (y b).D.activeSlots)
    (u : ∀ b, SlotDual (y b) (a b)) (Γ : Formula.Context α) :=
  TensorPlay.Entries Γ (fun b => (y b).D.scalarBasis)
    (fun b => SlotFrame.tensorBasis (y b).D (a b)) u

theorem compareAt (y : α → ChiefJob) (h : ChartData Γ y)
    (a : ∀ b, (y b).D.activeSlots) (ha : Spectral.At Γ (fun b => (y b).D.activeRows) a)
    (g : ∀ b, (y b).D.slotFix (a b)) (hg : Scan.Table Γ (fun b => (y b).act (g b).val))
    (u v : ∀ b, SlotDual (y b) (a b)) (hu : readsForm y a u Γ) (hv : readsForm y a v Γ)
    (r s : ∀ b, Fin (((y b).D.activeDegree (a b))^4))
    (hr : Num Γ (fun b => (r b).val)) (hs : Num Γ (fun b => (s b).val))
    (q : α → Prop)
    (eq : ∀ z, let w := Physical.testVector (y z).D (a z)
               let e := SlotFrame.moved (y z).D (a z) (g z)
               u z (w (r z)) * v z (e (w (s z))) =
                 u z (w (s z)) * v z (e (w (r z))) ↔ q z) :
    Num Γ (fun b => bit (q b)) := by
  let L := layers h
  exact TensorPlay.decideMinor (b := fun z => SlotFrame.tensorBasis (y z).D (a z))
    (a := fun z => SlotFrame.moved (y z).D (a z) (g z)) (f := u) (g := v)
    (L.data.scalarBasis (fun z => (y z).D)) (extent L a ha) (tensorLift y h a ha g hg) hu hv
    (fun z => (r z).cast (SlotFrame.extent_eq (y z).D (a z)).symm)
    (fun z => (s z).cast (SlotFrame.extent_eq (y z).D (a z)).symm) hr hs q eq

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
