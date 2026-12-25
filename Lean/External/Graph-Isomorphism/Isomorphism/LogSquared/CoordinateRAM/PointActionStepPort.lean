module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepDigits

@[expose] public section

/-! # Separate the numerical read from the dependent block labels -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical


open GI.FiniteAlgebra GI.Vector.Affine PointBoard
open GI.FiniteAlgebra.ExtensionRows
open scoped TensorProduct
namespace JobTape

open SampleChart GI.RAM.Quartic.Elimination
abbrev SlotAction (v : ChiefJob) (j : Index v) (a : v.D.activeSlots) :=
  (frame v j).R.spaceAt a ≃ₗ[v.N.powerBase.K] (frame v j).R.spaceAt a

def Descends (v : ChiefJob) (j : Index v) (a : v.D.activeSlots)
    (A : Physical.ActiveEnd v.D a) (T : SlotAction v j a) : Prop :=
  ∀ x, (frame v j).R.projectAt a (A x) = T ((frame v j).R.projectAt a x)

def Entry (v : ChiefJob) (j : Index v) (a : v.D.activeSlots)
    (T : SlotAction v j a) (r s : ℕ) (w : v.N.powerBase.K) : Prop :=
  ∃ p q : Fin (Tape.activeWidth v.D v.covers v.main (atRow v j) a),
    p.val = r ∧ q.val = s ∧
      let c := Tape.activeBasis v.D v.covers v.main (atRow v j) a
      c.repr (T (c q)) p = w

abbrev ActiveTable (Γ : Formula.Context α) {y : α → ChiefJob}
    (a : ∀ b, (y b).D.activeSlots) (A : ∀ b, Physical.ActiveEnd (y b).D (a b)) :=
  Spectral.Table Γ (fun b => (y b).D.scalarBasis)
    (fun b => List.finRange (SlotFrame.extent (y b).D (a b)))
    (fun b => LinearMap.toMatrixAlgEquiv (SlotFrame.tensorBasis (y b).D (a b)) (A b))

theorem readEntry {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))
    (a : ∀ b, (y b).D.activeSlots) (ha : Spectral.At Γ (fun b => (y b).D.activeRows) a)
    (A : ∀ b, Physical.ActiveEnd (y b).D (a b))
    (T : ∀ b, SlotAction (y b) (i b) (a b)) (ht : ActiveTable Γ (y := y) a A)
    (he : ∀ b, Descends (y b) (i b) (a b) (A b) (T b)) (r s : α → ℕ)
    (hr : Num Γ r) (hs : Num Γ s) (v : ∀ b, (y b).N.powerBase.K)
    (hv : ∀ b, Entry (y b) (i b) (a b) (T b) (r b) (s b) (v b)) :
    TensorPlay.Scalar Γ (fun b => (y b).D.scalarBasis) v :=
  atDigits h i hi a ha A T ht he r s hr hs v hv

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
