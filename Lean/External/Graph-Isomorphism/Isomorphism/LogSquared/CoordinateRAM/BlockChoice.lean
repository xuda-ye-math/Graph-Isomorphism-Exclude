module

public import Isomorphism.LogSquared.CoordinateRAM.RefinedLink
public import GIReduce.LogSquared.Coordinates.RefinedWhole

@[expose] public section

/-! # Select a local projector using a bit computed before reading the block -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Position.Batches GI.Vector.Source
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule


open GI.RAM.First.Quartic.Inflation.Affine GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical

variable {y : α → ChiefJob} (h : ChartData Γ y) (i : ∀ b, Index (y b))
    (hi : Num Γ (fun b => (i b).val))

variable (a : ∀ b, (y b).D.activeSlots)
    (ha : Spectral.At Γ (fun b => (y b).D.activeRows) a)

def LocalBlock (Γ : Formula.Context α) {y : α → ChiefJob}
    (i : ∀ b, Index (y b)) (a : ∀ b, (y b).D.activeSlots) :=
  ∃ A : ∀ b, Physical.ActiveEnd (y b).D (a b),
    (∀ b, Preserves (y b) (i b) (a b) (A b)) ∧ BlockTable Γ (y := y) a A

theorem blockCases (P : α → Prop) (hp : Num Γ (fun b => bit (P b)))
    (yes : LocalBlock (Γ.reindex (@Subtype.val α P))
      (y := fun z => y z.val) (fun z => i z.val) (fun z => a z.val))
    (no : LocalBlock (Γ.reindex (@Subtype.val α (fun b => ¬ P b)))
      (y := fun z => y z.val) (fun z => i z.val) (fun z => a z.val)) :
    LocalBlock Γ (y := y) i a := by
  obtain ⟨f,hf,u⟩ := yes
  obtain ⟨g,hg,v⟩ := no
  let A : ∀ b, Physical.ActiveEnd (y b).D (a b) :=
    fun b => if hb : P b then f ⟨b,hb⟩ else g ⟨b,hb⟩
  refine ⟨A,?_,?_⟩
  · intro b
    dsimp only [A]
    split
    · exact hf ⟨b,‹P b›⟩
    · exact hg ⟨b,‹¬ P b›⟩
  apply cases_word hp
  · apply Word.congr u
    intro z
    dsimp only [A]
    rw [dite_eq_left z.property]
  apply Word.congr v
  intro z
  dsimp only [A]
  rw [dite_eq_right z.property]

include h in
theorem blockIdentity (hn : ∀ b, ¬ compress (y b).D (a b))
    (off : ∀ b, ¬ refineSlot (y b).D (Physical.first (y b).D (a b)) = true) :
    LocalBlock Γ (y := y) i a := by
  refine ⟨fun _ => 1,fun b => Physical.plain_preserves _ _ _ _ _ (hn b) (off b),?_⟩
  apply Word.congr (Spectral.Table.constOne (h.data.scalarBasis (fun b => (y b).D))
    (layers h).fourthLength (fun b => (y b).N.fourthRows_spec))
  intro b
  exact congrArg (Spectral.encode (y b).D.scalarBasis (y b).N.fourthRows)
    (Physical.whole_matrix (y b).D (a b)).symm

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
