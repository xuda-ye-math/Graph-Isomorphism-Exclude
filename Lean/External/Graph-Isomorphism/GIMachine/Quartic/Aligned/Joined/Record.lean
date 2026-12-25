module

public import GIMachine.Quartic.Aligned.Joined.Normalize
public import GIMachine.Quartic.Aligned.Joined.Select

@[expose] public section

/-!
# Building the three candidates on two successful replies

The two restart packets are normalized separately. The fixed outcome
uses the same old packet and two projected compressed cosets. The
selector receives just two one-bit comparisons to the constant one.
-/

noncomputable section

namespace GI.RAM.QuarticJoined

open Formula First First.Image GI.Faithful GI.Faithful.Linked

namespace Layout

variable (D : Layout)

open GI.RAM.Quartic.Aligned.Common

variable {α : Type} {Γ : Context α} {L : α → Layout} {tail : α → Bits}
    {z l r : ∀ a, (L a).Coset} (H : Display Γ L tail)

include H

theorem Display.left_rep (hz : Word Γ (fun a => (L a).cosetWord (z a))) :
    Scan.Table Γ (fun a => front (L a).A (L a).B (z a).rep) :=
  Atom.Pointwise.left_table (m := fun a => (L a).t) (H.s.add H.n) (H.read hz).2
    (fun a => front_apply (L a).A (L a).B (z a).rep)

theorem Display.small_word (hz : Word Γ (fun a => (L a).cosetWord (z a)))
    (hl : Word Γ (fun a => (L a).cosetWord (l a))) :
    Word Γ (fun a => (L a).smallWord (z a) (l a)) := by
  have ht := H.s.add H.n
  have hg := Atom.Pointwise.left_list (fun a => (l a).generators)
    (fun a => front (L a).A (L a).B) (fun a => (L a).M.action) ht ht (H.read hl).1
    (fun a => front_apply (L a).A (L a).B)
  have rep := (H.left_rep hl).mul ((H.left_rep hz).inv ht) ht
  exact Word.append (hg.compressed ht) rep

theorem Display.bit (hz : Word Γ (fun a => (L a).cosetWord (z a)))
    (hl : Word Γ (fun a => (L a).cosetWord (l a))) :
    Num Γ (fun a => (L a).indicator (z a) (l a)) :=
  (H.read hz).1.included (H.grow_list hl) ((H.s.add H.n).add (H.s.add H.n))

theorem Display.record_word (hz : Word Γ (fun a => (L a).cosetWord (z a)))
    (hl : Word Γ (fun a => (L a).cosetWord (l a)))
    (hr : Word Γ (fun a => (L a).cosetWord (r a))) :
    Word Γ (fun a => ((L a).record (tail a) (z a) (l a) (r a)).wire) := by
  have left := H.normalize hl
  have right := H.normalize hr
  have state := (Fields.frame_word H.root).append hz
  have pair := (Fields.frame_word state).append
    ((Fields.frame_word (H.small_word hz hl)).append (H.small_word hz hr))
  have second := right.length.put.append (right.append pair)
  have first := left.length.put.append (left.append second)
  exact (Word.bit _ true).append ((Num.const _ 1).put.append
    ((H.bit hz hl).put.append ((H.bit hz hr).put.append first)))

end Layout
end GI.RAM.QuarticJoined
