module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Transport.Zero
public import GIMachine.First.Labels.Transform

@[expose] public section

/-!
# A fixed polynomial block for the vector dispatch

A true bit is followed by the final answer. A false bit is followed by
the unchanged packet, ready for a nonzero call. The only predicates
tested by the block are the two coordinate vanishing tests.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Transport

open GI.RAM GI.RAM.Formula GI.RAM.First.Image
open scoped Classical

def Query.prepared (q : Query) : Bits :=
  if q.trivial then true :: q.trivialReply else false :: q.word

theorem Data.prepared {α : Type} {Γ : Context α} {X : α → Query} (h : Data Γ X) :
    Word Γ (fun a => (X a).prepared) := by
  apply (Word.iteEq h.trivial (Num.const Γ 1) ((Word.bit Γ true).append h.trivialReply)
    ((Word.bit Γ false).append h.word)).congr
  intro a
  simp only [Query.prepared,bit_eq]
  rfl

theorem dispatch : First.Labels.Transform Query.word Query.prepared :=
  fun X hw => (Data.of_word (X := X) hw).prepared

structure Gate where
  code : ℕ → Program
  A : ℕ
  b : ℕ
  runs : ∀ (m : ℕ) (q : Query) (s : State), First.high m s →
    RunsTo (code m) (s.set 0 q.word) (s.set 0 q.prepared) (A * (q.word.length+1)^b)

theorem exists_gate : Nonempty Gate := by
  obtain ⟨p,A,b,hp⟩ := dispatch.program
  exact ⟨⟨p,A,b,hp⟩⟩

def gate : Gate := Classical.choice exists_gate

end GI.Quartic.Large.Linear.Jobs.Transport
