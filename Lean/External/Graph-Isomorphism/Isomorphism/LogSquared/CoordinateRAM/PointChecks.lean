module

public import Isomorphism.LogSquared.CoordinateRAM.PointTest

@[expose] public section

/-! # Separate the generator motion test from identity and local products -/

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

namespace JobTape
def Outer (Γ : Formula.Context α) (x : α → PointBoard) :=
  ∀ j : ∀ i, Fin (x i).s.length, Num Γ (fun i => (j i).val) →
  ∀ k l : ∀ i, (x i).Site, Num Γ (fun i => (k i).val) → Num Γ (fun i => (l i).val) →
    Num Γ (fun i => bit ((x i).follows ((x i).s.get (j i)) (k i) (l i)))

def Products (Γ : Formula.Context α) (x : α → PointBoard) :=
  ∀ g, PointBoard.Indexed Γ x g →
  ∀ c d : ∀ i, (x i).Cell, PointBoard.Located Γ x c →
    PointBoard.Located Γ x d → (∀ i, (x i).follows (g i) (c i).1 (d i).1) →
    Num Γ (fun i => bit ((x i).multiplies (g i) (c i) (d i)))

theorem combine {x : α → PointBoard} (size : PointBoard.Lengths Γ x)
    (move : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      Outer Δ (fun i => x (e i)))
    (multiply : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      Products Δ (fun i => x (e i))) : PointBoard.LocalTests Γ x where
  toLengths := size
  outer inc g hg k l hk hl := by
    cases hg with
    | unit =>
      apply (bit_eq_num hk hl).congr
      exact fun i => congrArg bit (propext (sameAxis _ _ _).symm)
    | generator j hj => exact move inc j hj k l hk hl
  localProduct inc := multiply inc

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
