module

public import Isomorphism.LogSquared.LocalRAM.Seeds

@[expose] public section

/-! # Reduction of the row service to its two initial comparisons -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

namespace Bilateral

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.LogSquared.Feedback

variable {α : Type} {Γ : Formula.Context α}
    {y : α → Job} {main : GI.CFSG} {S : α → Seeds}

structure Reader (main : GI.CFSG) (Γ : Formula.Context α) (y : α → Job) (S : α → Seeds) : Prop where
  short : ∀ {β : Type} {Δ : Context β} {g : β → α}, Inclusion Γ Δ g →
    ∀ x : β → Row, Visible Δ x → (∀ i, (x i).u.d = (y (g i)).d) →
      Row.ShortBasis Δ x ∧
      ∀ (z : ∀ i, Option (x i).shortState) (l : β → Script),
        (∀ i, (S (g i)).short (x i) (z i) (l i)) →
        Plays Δ l (fun i => (x i).shortCode (z i))
  long : ∀ {β : Type} {Δ : Context β} {g : β → α}, Inclusion Γ Δ g →
    ∀ x : β → Row, Visible Δ x → (∀ i, (x i).u.d = (y (g i)).d) →
      ExpandedData main Δ x ∧
      ∀ (z : ∀ i, Option (x i).longState) (l : β → Script),
        (∀ i, (S (g i)).long (x i) (z i) (l i)) →
        Plays Δ l (fun i => (x i).longCode (z i))

theorem Reader.player (h : Reader main Γ y S) (hy : Job.Reads Γ y) (aff : α → AffineSpec) :
    Pass.RowPlayer Γ (fun i => (S i).policy main (y i).d (aff i)) := by
  intro β Δ g inc u screen b w r s hw ok
  let x : β → Row := fun i => ⟨u i,w i⟩
  have vis : Visible Δ x := ⟨screen,hw⟩
  cases b with
  | false =>
    have hd : ∀ i, (x i).u.d = (y (g i)).d := fun i => (ok i).1
    obtain ⟨data,start⟩ := h.short inc x vis hd
    exact (Row.shortControl hy inc hd screen.data.measure data).play
      (initial := fun i => (S (g i)).short (x i)) start r s (fun i => (ok i).2)
  | true =>
    have hd : ∀ i, (x i).u.d = (y (g i)).d := fun i => (ok i).1
    obtain ⟨data,start⟩ := h.long inc x vis hd
    exact (Row.longControl hy inc hd screen.data.measure (fun i => (x i).joined main)
      data.base data.left data.right).play
      (initial := fun i => (S (g i)).long (x i)) start r s (fun i => (ok i).2)

end Bilateral
end GI.LogSquared.Wide.Wire
end
