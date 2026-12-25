module

public import GIMachine.First.Quartic.Projection.Listed.Model
public import Isomorphism.First.Quartic.Projection.Cyclic.Pairs

@[expose] public section

/-!
# One paired equality filter

The input can be a correlated coset produced by an earlier test.
An absent coset is represented internally by a dummy singleton and
the final tag suppresses the result of the dummy computation.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Cyclic

open GI.Faithful GI.Position GI.Position.Equalizer
open Formula First ShortRead

variable {α : Type} {Γ : Context α}

def argument (M : Listed.Model) (r : Report (M.S × M.S)) : M.Pair :=
  r.answer.getD ⟨[],1⟩

theorem argument_word (M : α → Listed.Model) (r : ∀ a, Report ((M a).S × (M a).S))
    (hn : Num Γ (fun a => (M a).n))
    (hr : Word Γ (fun a => (M a).answer (r a).answer)) :
    Word Γ (fun a => (M a).coset (argument (M a) (r a))) :=
  Pullback.content (fun a => (M a).action) (fun a => (r a).answer) (hn.add hn) hr

theorem filter_answer (M : Listed.Model) (r : Report (M.S × M.S)) :
    (Positions.filterPairs M.R (Positions.numbers M.q) r).answer =
      r.answer.bind (fun p => M.shorten (M.run p).answer) := by
  rw [Positions.filterPairs,Fintype.card_fin]
  cases r.answer <;> rfl

theorem filterPairs (M : α → Listed.Model) (r : ∀ a, Report ((M a).S × (M a).S))
    (hn : Num Γ (fun a => (M a).n))
    (hr : Word Γ (fun a => (M a).answer (r a).answer))
    (run : Word Γ (fun a => (M a).answer ((M a).run (argument (M a) (r a))).answer)) :
    Word Γ (fun a => (M a).answer
      (Positions.filterPairs (M a).R (Positions.numbers (M a).q) (r a)).answer) := by
  have h := shorten (fun a => (M a).action) (fun a => Wreath.square_injective _ (M a).inj)
    (fun a => member (M a).R) (fun a => member_spec (M a).R)
    (fun a => ((M a).run (argument (M a) (r a))).answer) (hn.add hn) run
  apply (hr.iteTop h (Word.bit Γ false)).congr
  intro a
  rw [filter_answer]
  dsimp only [argument]
  cases (r a).answer <;> rfl

end GI.RAM.QuarticProjection.Cyclic
