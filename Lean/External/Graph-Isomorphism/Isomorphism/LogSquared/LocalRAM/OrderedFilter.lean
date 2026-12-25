module

public import Isomorphism.LogSquared.LocalRAM.LateRelations

@[expose] public section

/-! # Filtering a list while keeping the original order and membership proofs -/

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

open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

namespace Thin

variable {X : Type} (P : X → Prop) [DecidablePred P]

def restrictList (l : List X) : List (Subtype P) :=
  l.filterMap fun x => if h : P x then some ⟨x,h⟩ else none

theorem restrict_nodup {l : List X} (h : l.Nodup) : (restrictList P l).Nodup := by
  have key : ∀ (a : X) (b : Subtype P), b ∈ (if h : P a then some (⟨a, h⟩ : Subtype P) else none) → b.val = a := by
    intro a b hb
    split at hb
    · exact (congrArg Subtype.val (Option.some.inj hb)).symm
    · exact absurd hb (by simp)
  unfold restrictList
  apply List.Nodup.filterMap _ h
  intro a a' b hb hb'
  exact (key a b hb).symm.trans (key a' b hb')

theorem restrict_length (l : List X) :
    (restrictList P l).length = (l.map fun x => if P x then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    unfold restrictList at ih ⊢
    by_cases hx : P x <;> simp [hx,ih,Nat.add_comm]

theorem restrict_flat (l : List X) (f : X → List Bool) :
    (restrictList P l).flatMap (fun x => f x.val) = l.flatMap fun x => if P x then f x else [] := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    unfold restrictList at ih ⊢
    by_cases hx : P x <;> simp [hx,ih]

end Thin

end Bilateral
end GI.LogSquared.Wide.Wire
end
