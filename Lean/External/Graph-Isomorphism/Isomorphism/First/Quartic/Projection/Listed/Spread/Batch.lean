module

public import GIMachine.First.Quartic.Projection.Listed.Wire
public import GIMachine.First.Quartic.LabelStack.Queue

@[expose] public section

/-!
# Reading and writing a suspended equalizer batch

Read the depth first and then consume three length-delimited records.
The remaining suffix is the ordered sequence of results. Neither the
pending list nor the results require a count or a nonempty assumption.
-/

namespace GI.RAM.QuarticProjection.Listed.Spread

open Formula First

variable {α : Type} {Γ : Context α}

theorem read (N : α → ℕ) (v : α → Bits)
    (h : Word Γ (fun a => Codec.nat.put (N a) ++ v a)) :
    Num Γ N ∧ Word Γ v :=
  Labels.readNat h

theorem unframe (u v : α → Bits)
    (h : Word Γ (fun a => Driver.frame (u a) ++ v a)) :
    Word Γ u ∧ Word Γ v :=
  Labels.readPair (h.congr fun a => Quartic.LabelStack.frame_eq (u a) (v a))

variable (M : α → Model) (b : ∀ a, (M a).Batch)

theorem batch_read (h : Word Γ (fun a => (M a).batch (b a))) :
    Num Γ (fun a => (b a).depth) ∧
    Word Γ (fun a => mask (b a).left) ∧
    Word Γ (fun a => mask (b a).right) ∧
    Word Γ (fun a => (M a).goals (b a).todo) ∧
    Word Γ (fun a => (M a).results (b a).answers) := by
  unfold Model.batch at h
  obtain ⟨hd,h⟩ := read _ _ h
  obtain ⟨hl,h⟩ := unframe _ _ h
  obtain ⟨hr,h⟩ := unframe _ _ h
  exact ⟨hd,hl,hr,unframe _ _ h⟩

theorem batch_write (hd : Num Γ (fun a => (b a).depth))
    (hl : Word Γ (fun a => mask (b a).left))
    (hr : Word Γ (fun a => mask (b a).right))
    (hg : Word Γ (fun a => (M a).goals (b a).todo))
    (hs : Word Γ (fun a => (M a).results (b a).answers)) :
    Word Γ (fun a => (M a).batch (b a)) :=
  hd.put.append ((First.Listed.Pack.frame_word hl).append
    ((First.Listed.Pack.frame_word hr).append ((First.Listed.Pack.frame_word hg).append hs)))

end GI.RAM.QuarticProjection.Listed.Spread
