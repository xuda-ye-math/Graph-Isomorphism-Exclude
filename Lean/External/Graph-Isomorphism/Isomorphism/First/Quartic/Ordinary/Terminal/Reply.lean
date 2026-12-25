module

public import Isomorphism.First.Quartic.Ordinary.Terminal.Segment
public import Isomorphism.First.Quartic.Ordinary.Pairs.Reply

@[expose] public section

/-!
# Removing the extra block point from a terminal answer

Only the inner coset is renumbered. The outer option records whether
the search succeeded, including the case of an empty intersection.
-/

namespace GI.Quartic.Large.Linear.Engine.Terminal

open GI.Faithful GI.RAM GI.RAM.Formula GI.RAM.ShortRead.Second

variable {α : Type} {Γ : Context α} {x : α → Sample}

theorem toBase (hx : Given Γ x) (z : ∀ i, Option (x i).t.Reply)
    (hw : Word Γ (fun i => QuarticProjection.output (QuarticProjection.number (x i).t) (z i))) :
    Word Γ (fun i => (x i).terminal (z i)) := by
  let y := fun i => (z i).getD none
  have inner : Word Γ (fun i => answer (x i).t (y i)) := by
    apply (hw.iteTop (hw.drop (Num.const _ 1)) (Word.bit _ false)).congr
    intro i
    unfold y
    cases z i <;> rfl
  have h := (Pairs.reply x y hx.n).mpr inner
  apply (hw.iteTop ((Word.bit _ true).append h) (Word.bit _ false)).congr
  intro i
  unfold y
  cases z i <;> rfl

theorem failure {z : ∀ i, Option (x i).t.Reply}
    (hw : Word Γ (fun i => (x i).terminal (z i))) :
    Num Γ (fun i => First.Image.bit (z i = none)) := by
  apply (hw.iteTop (Word.const _ []) (Word.bit _ true)).length.congr
  intro i
  cases z i with
  | none => exact (First.Image.bit_true rfl).symm
  | some _ => exact (First.Image.bit_false (Option.some_ne_none _)).symm

end GI.Quartic.Large.Linear.Engine.Terminal
