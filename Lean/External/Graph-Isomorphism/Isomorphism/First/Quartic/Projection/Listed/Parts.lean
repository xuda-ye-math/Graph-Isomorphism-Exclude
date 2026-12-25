module

public import GIMachine.First.Quartic.Projection.Listed.Forward
public import Isomorphism.First.Quartic.Projection.Listed.Spread.Batch
public import Isomorphism.First.Quartic.Projection.Listed.Visible

@[expose] public section

/-!
# Reading and writing a traversal state

A branch runs on the restricted family of inputs with the chosen
tag. This lets each formula use its own typed view of the frame.
-/

namespace GI.RAM.QuarticProjection.Listed

open Formula First.Image

variable {α β : Type} {Γ : Context α} {f w : α → Bits} {M : α → Model}

theorem Data.reindex (D : Data Γ M) (e : β → α) :
    Data (Γ.reindex e) (fun b => M (e b)) := D.weaken (e := e) ⟨id,fun _ _ => rfl⟩

namespace Parts

theorem branch {P : α → Prop} (h : Num Γ (fun a => bit (P a)))
    (yes : ∀ {β : Type} (e : β → α), (∀ b, P (e b)) → Word (Γ.reindex e) (fun b => f (e b)))
    (no : ∀ {β : Type} (e : β → α), (∀ b, ¬ P (e b)) → Word (Γ.reindex e) (fun b => f (e b))) :
    Word Γ f :=
  cases_word h (yes _ Subtype.property) (no _ Subtype.property)

theorem top (h : Word Γ w)
    (yes : ∀ {β : Type} (e : β → α), (∀ b, (w (e b)).headD false = true) →
      Word (Γ.reindex e) (fun b => f (e b)))
    (no : ∀ {β : Type} (e : β → α), (∀ b, (w (e b)).headD false = false) →
      Word (Γ.reindex e) (fun b => f (e b))) : Word Γ f := by
  have hb : Num Γ (fun a => bit ((w a).headD false = true)) := by
    apply (h.iteTop (Word.bit Γ true) (Word.const Γ [])).length.congr
    intro a
    split
    · exact (bit_true ‹_›).symm
    · exact (bit_false ‹_›).symm
  exact branch hb yes (fun e he => no e (fun b => Bool.eq_false_iff.mpr (he b)))

theorem empty (h : Word Γ w)
    (yes : ∀ {β : Type} (e : β → α), (∀ b, w (e b) = []) → Word (Γ.reindex e) (fun b => f (e b)))
    (no : ∀ {β : Type} (e : β → α), (∀ b, w (e b) ≠ []) → Word (Γ.reindex e) (fun b => f (e b))) :
    Word Γ f := by
  refine branch (P := fun a => w a = []) ?_ yes no
  exact (bit_isZero h.length).congr fun _ => congrArg bit (propext List.length_eq_zero_iff)

theorem tail {r : α → Bool} (h : Word Γ (fun a => r a :: w a)) : Word Γ w :=
  h.drop (Num.const Γ 1)

theorem tag (b : Bool) (h : Word Γ w) : Word Γ (fun a => b :: w a) :=
  (Word.bit Γ b).append h

theorem frame {v : α → Bits} (hw : Word Γ w) (hv : Word Γ v) :
    Word Γ (fun a => Driver.frame (w a) ++ v a) :=
  (First.Listed.Pack.frame_word hw).append hv

variable (M) (s : ∀ a, (M a).Stack)

theorem read (x : ∀ a, (M a).State) (h : Word Γ (fun a => (M a).encode (x a))) :
    Word Γ (fun a => (M a).task (x a).1) ∧ Word Γ (fun a => (M a).stack (x a).2) :=
  Spread.unframe _ _ h

theorem write (t : ∀ a, (M a).Task) (ht : Word Γ (fun a => (M a).task (t a)))
    (hs : Word Γ (fun a => (M a).stack (s a))) : Word Γ (fun a => (M a).encode (t a,s a)) :=
  frame ht hs

theorem test (n : α → ℕ) (I : ∀ a, (M a).SetOfSlots) (p : ∀ a, (M a).Pair)
    (hn : Num Γ n) (hi : Word Γ (fun a => mask (I a)))
    (hp : Word Γ (fun a => (M a).coset (p a))) :
    Word Γ (fun a => (M a).task (.test (n a) (I a) (p a))) :=
  tag false (tag false (hn.put.append (frame hi hp)))

theorem scan (b : ∀ a, (M a).Batch) (h : Word Γ (fun a => (M a).batch (b a))) :
    Word Γ (fun a => (M a).task (.scan (b a))) := tag false (tag true h)

theorem value (z : ∀ a, Option (M a).Pair) (h : Word Γ (fun a => (M a).answer (z a))) :
    Word Γ (fun a => (M a).task (.value (z a))) := tag true h

theorem push (k : Bool) (b : ∀ a, (M a).Batch)
    (hb : Word Γ (fun a => (M a).batch (b a))) (hs : Word Γ (fun a => (M a).stack (s a))) :
    Word Γ (fun a => (M a).stack ((k,b a)::s a)) := tag k (frame hb hs)

end Parts
end GI.RAM.QuarticProjection.Listed
