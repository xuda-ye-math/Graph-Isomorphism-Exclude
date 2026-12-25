module

public import Isomorphism.First.Quartic.Ordinary.RowRecover.Assemble
public import Isomorphism.First.Quartic.Ordinary.RowRecover.Validate

@[expose] public section

/-!
# Restoring the exact cover answer

The top answer is truncated before assembly. All branch choices are
read from the actual wire, with no condition on the answer's validity.
The returned list is shortened only after the local kernel is appended.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus.Data

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Faithful.Linked
open GI.Quartic.OrdinaryRAM.Regular.Rows.Panel (atIndex index_value collect)

variable {α : Type} {Γ : Context α} {d m s k n : α → ℕ}
    {G Q : α → Type} [∀ a, Group (G a)] [∀ a, Group (Q a)]
    {t : ∀ a, Linked.Input (d a) (m a) (s a) (k a) (n a) (G a) (Q a)}
    (h : Data Γ t)
include h

variable {M : ∀ a, Fin (k a) → Fin (k a) → Answer (G a)}
    (hw : Word Γ (fun a => matrix (t a) (M a)))
include hw

theorem restore (z : ∀ a, Answer (Q a))
    (hz : Word Γ (fun a => QuarticJoined.reply (t a).numbered (z a))) :
    Word Γ (fun a => QuarticJoined.reply (t a).coverNumbered ((t a).restore (M a) (z a))) := by
  let r := fun a => Linked.Input.clip (s a) (z a)
  let q := fun a => Solvable.representative (r a)
  let l := fun a => Solvable.generators (r a)
  have hr := clip z h.topDegree hz
  obtain ⟨hl,hq⟩ := Solvable.parts (fun a => (t a).numbered.action) r h.topDegree hr
  have hw' := (h.deltaList hw q hq l hl).append (h.kernel q hq hw)
  have hs := h.assemble hw q hq
  apply GI.Quartic.OrdinaryRAM.Regular.Rows.Paired.shorten
    (fun a => (t a).coverNumbered) _ h.degree
  apply (hr.iteTop ((Word.bit Γ true).append (Word.append hw' hs)) (Word.bit Γ false)).congr
  intro a
  dsimp only [l,q,r]
  cases Linked.Input.clip (s a) (z a) with
  | none => rfl
  | some b =>
    simp only [Solvable.generators,Solvable.representative,Option.map_some,Option.getD_some,
      ShortRead.Pullback.reply,GeneratorCoset.project,System.restore,List.map_append]
    rfl

end GI.RAM.Quartic.Focus.Data

