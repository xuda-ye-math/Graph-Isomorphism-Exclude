module

public import Isomorphism.LogSquared.LocalRAM.RegularTag

@[expose] public section

/-!
# Both row presentations at the request scale

The initial comparisons may read the constructed presentations.
Neither side of the join nor the shortened mark list is advice.
The degree equality is used to inherit the visible root scale.
-/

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

structure InitialCalls (main : GI.CFSG) (Γ : Formula.Context α) (y : α → Job) (S : α → Seeds) : Prop where
  short : ∀ {β : Type} {Δ : Context β} {g : β → α}, Inclusion Γ Δ g →
    ∀ x : β → Row, Visible Δ x → (∀ i, (x i).u.d = (y (g i)).d) →
      Row.ShortBasis Δ x →
      ∀ (z : ∀ i, Option (x i).shortState) (l : β → Script),
        (∀ i, (S (g i)).short (x i) (z i) (l i)) →
        Plays Δ l (fun i => (x i).shortCode (z i))
  long : ∀ {β : Type} {Δ : Context β} {g : β → α}, Inclusion Γ Δ g →
    ∀ x : β → Row, Visible Δ x → (∀ i, (x i).u.d = (y (g i)).d) →
      ExpandedData main Δ x →
      ∀ (z : ∀ i, Option (x i).longState) (l : β → Script),
        (∀ i, (S (g i)).long (x i) (z i) (l i)) →
        Plays Δ l (fun i => (x i).longCode (z i))

theorem Visible.bases {x : α → Row} (v : Visible Γ x) (main : GI.CFSG)
    (scale : Num Γ (fun i => (Scales.mk (x i).u.d).P)) :
    Row.ShortBasis Γ x ∧ ExpandedData main Γ x :=
  ⟨v.earlyBasis main scale Tag.tagIndex,v.expanded main scale⟩

theorem rootScale (hy : Job.Reads Γ y) {β : Type} {Δ : Context β}
    {g : β → α} (inc : Inclusion Γ Δ g) {x : β → Row}
    (hd : ∀ i, (x i).u.d = (y (g i)).d) :
    Num Δ (fun i => (Scales.mk (x i).u.d).P) :=
  (hy.scale.weaken inc).congr (fun i => congrArg (fun d => (Scales.mk d).P) (hd i).symm)

theorem InitialCalls.reader (plays : InitialCalls main Γ y S) (hy : Job.Reads Γ y) :
    Reader main Γ y S := by
  constructor
  · intro β Δ g inc x v hd
    have data := v.earlyBasis main (rootScale hy inc (x := x) hd) Tag.tagIndex
    exact ⟨data,plays.short inc x v hd data⟩
  intro β Δ g inc x v hd
  have data := v.expanded main (rootScale hy inc (x := x) hd)
  exact ⟨data,plays.long inc x v hd data⟩

theorem InitialCalls.player (plays : InitialCalls main Γ y S) (hy : Job.Reads Γ y)
    (aff : α → AffineSpec) :
    Pass.RowPlayer Γ (fun i => (S i).policy main (y i).d (aff i)) :=
  (plays.reader hy).player hy aff

end Bilateral
end GI.LogSquared.Wide.Wire
end
