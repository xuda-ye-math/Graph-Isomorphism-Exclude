module

public import GIMachine.First.Atom.Extract.Terminal
public import GIMachine.First.Atom.Grow.Closure
public import GIMachine.First.Atom.Grow.Outside

@[expose] public section

/-!
# The visible step and terminal expression

The child list is exactly the list given by the normal-piece routine.
Two tests decide whether to keep the old list. The terminal expression
uses the same abelian test to choose between the two exact searches.
-/

namespace GI.RAM.First.Atom.Extract.Task

open Formula Image

variable {α : Type} {Γ : Context α} (hp : PieceComputer) (t : α → Task)
    (hn : Num Γ (fun a => (t a).v.n)) (hw : Word Γ (fun a => (t a).word))

include hp hn hw

theorem partial_list : PermList Γ (fun a => (t a).part.gens.map (t a).v.act) :=
  hp (fun a => (t a).v) (fun a => (t a).gens) (fun a => (t a).generates) hn hw

theorem child_formula : Word Γ (fun a => (t a).child.word) :=
  Word.congr (partial_list hp t hn hw) (fun a => (t a).child_word.symm)

theorem abelian : Num Γ (fun a => bit (t a).part.abelian) := by
  have hs := partial_list hp t hn hw
  apply (Grow.isTrivial (hs.commutators hs hn) hn).congr
  intro a
  rw [Grow.abelian_map _ (t a).v.faithful (t a).part]

theorem count : Num Γ (fun a => (t a).outside.toList.length) := by
  have h := Grow.outside (fun a => (t a).v) (fun a => (t a).gens)
    (fun a => (t a).part.gens) hn hw (partial_list hp t hn hw)
  exact h.count.congr (fun _ => List.length_map _)

theorem next_word : Word Γ (fun a => (t a).next.word) := by
  have second := Word.iteEq (count hp t hn hw) (Num.const _ 0) hw (child_formula hp t hn hw)
  apply (Word.iteEq (abelian hp t hn hw) (Num.const _ 1) hw second).congr
  intro a
  simp only [bit_eq,next,done]
  by_cases ha : (t a).part.abelian = true
  · simp [ha]
  have h (y : Option (t a).v.G) : y.toList.length = 0 ↔ y.isNone := by
    cases y <;> simp
  simp [ha,h,apply_ite word]

theorem answer_word : Word Γ (fun a => (t a).answer) := by
  have yes := primary_result (fun a => (t a).child) hn (child_formula hp t hn hw)
  have no := chosen_word t hn hw
  apply (Word.iteEq (abelian hp t hn hw) (Num.const _ 1) yes no).congr
  intro a
  simp only [answer,bit_eq]
  rfl

end GI.RAM.First.Atom.Extract.Task
