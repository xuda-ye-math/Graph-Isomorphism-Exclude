module

public import Isomorphism.LogSquared.LocalRAM.SweepOrigin

@[expose] public section

/-! # Reduction of both initial players to table replay and the expanded comparison -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Sweep

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open Bilateral
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.RAM.Quartic.Aligned.Common

namespace Station

variable {e : ℕ} {y : Wire.Job} (a : Station y e) (main : GI.CFSG)

variable {α : Type} {Γ : Formula.Context α}
    {Y : α → Wire.Job} (A : ∀ i, Station (Y i) e) (L : α → Long)

def Expanded (main : GI.CFSG) (Γ : Context α) (Y : α → Wire.Job) (L : α → Long) : Prop :=
  ∀ {β : Type} {Δ : Context β} {g : β → α}, Inclusion Γ Δ g →
    ∀ x : β → Row, Visible Δ x → (∀ i, (x i).u.d = (Y (g i)).d) →
      ExpandedData main Δ x →
      ∀ (z : ∀ i, Option (x i).longState) (l : β → Script),
        (∀ i, L (g i) (x i) (z i) (l i)) →
        Plays Δ l (fun i => (x i).longCode (z i))

theorem reader (hy : Wire.Job.Reads Γ Y)
    (tables : TablesPlay Γ (fun i => (A i).port))
    (ok : ∀ i q, Wide.valid q ((A i).f q))
    (long : Expanded main Γ Y L) :
    Reader main Γ Y (fun i => (A i).seeds main (L i)) := by
  apply InitialCalls.reader _ hy
  constructor
  · intro β Δ g inc x v _ _ b l h
    exact short main A L hy tables ok inc x v b l h
  exact long

end Station

end GI.LogSquared.Wide.Wire.Sweep
end
