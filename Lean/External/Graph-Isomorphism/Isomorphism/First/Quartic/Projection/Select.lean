module

public import Isomorphism.First.Quartic.Projection.Tests
public import GIMachine.First.Cap.Log
public import GIReduce.Bound.Small.Projection

@[expose] public section

/-!
# Selecting the projection branch on the encoded packet

A zero tag carries a finished answer. A one tag keeps the entire
original request, with a second bit recording the cover order test.
The latter uses ceiling logarithms and never constructs a factorial.
-/

namespace GI.RAM.QuarticProjection

open GI.Faithful Formula First First.Image ShortRead.Second

variable {α : Type} {Γ : Context α} {d N : α → ℕ} {t : ∀ a, TopQuestion (d a)}

def choose {d : ℕ} (N : ℕ) (t : TopQuestion d) : Bits :=
  match t.quick with
  | some r => false :: answer t r
  | none => true :: decide t.affordable :: project N t

theorem expensive_word (hd : Num Γ d) (h : Word Γ (fun a => project (N a) (t a)))
    (p : ShortRead.Packet Γ (fun a => (t a).packet)) :
    Word Γ (fun a => true :: decide (t a).affordable :: project (N a) (t a)) := by
  have u := p.degree.mul (Cap.log_num (p.degree.add (Num.const _ 2)))
  have v := p.blocks.mul (Cap.log_num (p.blocks.add (Num.const _ 2)))
  have w := (u.mul p.blocks).add v
  have mark := Word.iteLe w hd (Word.bit _ true) (Word.bit _ false)
  apply ((Word.bit _ true).append (mark.append h)).congr
  intro a
  split
  · rw [decide_eq_true (show (t a).affordable from ‹_›)]
    rfl
  · rw [decide_eq_false (show ¬(t a).affordable from ‹_›)]
    rfl

theorem choose_word (hd : Num Γ d) (h : Word Γ (fun a => project (N a) (t a))) :
    Word Γ (fun a => choose (N a) (t a)) := by
  have p := (parse_project (t := t) (N := N) h).2
  have hl := numbered (t := t) p (fun a => (t a).left) p.left
  have hr := numbered (t := t) p (fun a => (t a).right) p.right
  have hn : Num Γ (fun a => degree (t a)) := p.blocks.add (p.blocks.mul p.degree)
  let φ := fun a => number (t a)
  have inj := fun a => faithful (t a)
  have hx := contained φ inj hn hl hr
  have hy := contained φ inj hn hr hl
  have ha := apart φ inj hn hl hr
  have yes := (Word.bit _ false).append (answer_some (t := t) (x := fun a => (t a).left) hl)
  have no := (Word.bit _ false).append (answer_some (t := t) (x := fun a => (t a).right) hr)
  have tail := expensive_word (N := N) (t := t) hd h p
  apply (Word.iteEq hx (Num.const _ 1) yes (Word.iteEq hy (Num.const _ 1) no
    (Word.iteEq ha (Num.const _ 1) (Word.const _ [false,false]) tail))).congr
  intro a
  simp only [bit_eq, choose, TopQuestion.quick, Quick.check]
  split
  · rfl
  split
  · rfl
  split <;> rfl

end GI.RAM.QuarticProjection
