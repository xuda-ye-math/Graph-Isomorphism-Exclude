module

public import Isomorphism.LogSquared.CoordinateRAM.Loop

@[expose] public section

/-! # Reduce the moving branch to a test on a single stationary list -/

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

def StationaryTest : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ a : ∀ b, (y b).D.activeSlots, Spectral.At Γ (fun b => (y b).D.activeRows) a →
    ∀ f : ∀ b, refineSlot (y b).D (a b) = true,
    ∀ g : ∀ b, (y b).D.slotFix (a b), Scan.Table Γ (fun b => (y b).act (g b).val) →
    ∀ m n : α → ℕ, Num Γ m → Num Γ n →
    Num Γ (fun b => bit (Physical.lineAction (y b).D (y b).covers (y b).main
      (a b) (f b) (g b) (m b) (n b)))

theorem lineMotion (test : StationaryTest) : LineMotion := by
  intro α Γ y h w g hg i j hi hj a ha hf
  have target := extraDigit h w j hj a ha
  have source := extraDigit h w i hi _ ((layers h).activePerm a ha g hg)
  have loop := loopTable h g hg a ha
  have ht := test y h _ (orbitData (layers h) a ha).1 hf
    (fun b => Physical.stepAt (y b).D (g b) (a b)) loop _ _ source target
  exact ht.congr fun b => congrArg bit
    (propext (Physical.selected_test _ _ _ _ _ _ _ (hf b)).symm)

theorem recover_stationary (counts : LineCounts) (test : StationaryTest) (f : FixedVisible) :
    Renders := recover_flagged counts (lineMotion test) f

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
