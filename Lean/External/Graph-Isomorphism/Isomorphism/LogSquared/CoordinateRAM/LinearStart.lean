module

public import Isomorphism.LogSquared.CoordinateRAM.SlotList
public import Isomorphism.LogSquared.CoordinateRAM.FamilyDispatch

@[expose] public section

/-! # Reduce the linear family to one specified covector in the original frame -/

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


private theorem linearTag {n : ℕ} (x : Answer n)
    (ha : TensorPlay.firstBit (markOf x) = false)
    (hb : TensorPlay.nextBit (markOf x) = false) : x.2 = .sl := by
  obtain ⟨j,t⟩ := x
  cases t <;> first | rfl | contradiction

def LinearStart : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ a : ∀ b, (y b).D.activeSlots, Spectral.At Γ (fun b => (y b).D.activeRows) a →
    ∀ f : ∀ b, refineSlot (y b).D (a b) = true,
    (∀ b, (chosenAnswer (y b).D (a b) (f b)).2 = .sl) →
    TensorPlay.Entries Γ (fun b => (y b).D.scalarBasis)
      (fun b => SlotFrame.display (y b).D (a b))
      (fun b => slotSeed (y b).D (a b) (y b).covers (y b).main (f b))

theorem linearFromSeed (seed : LinearStart) : FamilyRead false false := by
  intro α Γ y h a ha f hd hl
  have tag := fun b => linearTag (chosenAnswer (y b).D (a b) (f b)) (hd b) (hl b)
  exact slotList (layers h) a ha (fun b => (y b).main) h.scale
    (fun b => ((refine_iff (y b).D (a b)).mp (f b)).1) (fun b => (y b).covers) f tag
    (@seed α Γ y h a ha f tag)

theorem recover_seed (seed : LinearStart) (symplectic : FamilyRead false true)
    (unitary : FamilyRead true false) (quadratic : FamilyRead true true) (fixed : FixedVisible) :
    Renders := recover_families (linearFromSeed seed) symplectic unitary quadratic fixed

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
