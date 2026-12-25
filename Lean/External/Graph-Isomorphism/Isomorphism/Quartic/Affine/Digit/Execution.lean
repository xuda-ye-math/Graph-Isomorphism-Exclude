module

public import Isomorphism.Quartic.Affine.Digit.Advance
public import Isomorphism.Quartic.Affine.Digit.Budget
public import Isomorphism.Quartic.Affine.Digit.Loop
public import Isomorphism.Quartic.Affine.Principal.Control
public import Isomorphism.First.Quartic.Projection.Inflation.Affine.Iterate

@[expose] public section

/-!
# Executing the bounded digit loop

A true first bit selects an active cursor and a false first bit selects a
completed one. Completed words are returned unchanged. The number of
iterations is the square of the original permutation degree plus one, so
the counter is available before the first query, even when the selected
row never moves. The space bound is uniform over all intermediate words.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit.Cursor

open Formula Image GI.Faithful GI.Vector.Affine
open Principal.Control GI.RAM.QuarticProjection.Inflation.Linear

variable {i : ℕ} {E : Short.Engine}

def activeRow (i : ℕ) (E : Short.Engine) : Relation :=
  Principal.Control.row (fun t : Σ z : Case i, z.M.G => t.1.d) (fun t => t.1.cap)
    (fun t => t.1.live t.2) (fun t => t.1.advance E t.2)

def rest : Relation := fun _ _ x y => y = false :: x

theorem active_program (h : Advances i E) : Principal.Control.Runs (activeRow i E) :=
  from_routine fun e => h (fun a => (e a).1) (fun a => (e a).2)

theorem rest_program : Principal.Control.Runs rest := by
  intro α d c x y valid k
  apply Flow.word
  exact ((Word.bit _ false).append (Restrict.input x)).congr fun t => (valid t).symm

theorem transition {z : Case i} (c : Cursor z) :
    either (activeRow i E) rest z.d z.cap c.wire (wire (step E c)) := by
  cases c with
  | active t sh q =>
    exact ⟨⟨z.replace t sh,q⟩,rfl,rfl,rfl,active_step E t sh q⟩
  | found => rfl
  | failed => rfl

variable {α : Type} {Γ : Context α} (z : α → Case i)

theorem start (hw : Word Γ (fun a => (z a).argument)) :
    Word Γ (fun a => wire (tape E (z a) 0)) := by
  have h := Visible.read (z := z) hw
  have one : Scan.Table Γ (fun a => (z a).u 1) :=
    Word.congr (Scan.Table.identity h.parent.degree) fun a =>
      congrArg (Codec.permutation _).put (map_one (z a).u).symm
  exact (Word.bit _ true).append ((GI.RAM.Quartic.Aligned.Common.Fields.frame_word one).append hw)

theorem counter (hw : Word Γ (fun a => wire (tape E (z a) 0))) :
    Num Γ (fun a => Fintype.card (z a).P ^ 2 + 1) := by
  have h : Word Γ (fun a => (z a).live 1) := (hw.drop (Num.const Γ 1)).congr fun _ => rfl
  have hm := (Live.read (z := z) (q := fun _ => 1) h).basic.parent.degree
  apply ((hm.mul hm).add (Num.const Γ 1)).congr
  intro a
  rw [(z a).view.size,pow_two]

theorem read_final (hw : Word Γ (fun a => wire (tape E (z a) (Fintype.card (z a).P ^ 2 + 1)))) :
    Word Γ (fun a => (z a).output E) := by
  have hf := hw.congr fun a => tape_last E (z a)
  exact (hf.drop (Num.const Γ 1)).congr fun _ => rfl

theorem execute (h : Advances i E) : Digit.Runs i E := by
  intro β f k
  let w := fun a j => wire (tape E (f a) j)
  have h0 := start (E := E) f (Restrict.input _)
  have hn := counter (E := E) f (Restrict.input _)
  have machine : Principal.Control.Runs (either (activeRow i E) rest) :=
    Principal.Control.Runs.branch (active_program h) rest_program
  have body := machine (fun t : β × ℕ => (f t.1).d) (fun t => (f t.1).cap)
    (fun t => w t.1 t.2) (fun t => w t.1 (t.2+1)) (fun t => by
      dsimp only [w]
      rw [tape_step]
      exact transition _) (k+1)
  have loop := Flow.iterateCap (w := w) (d := fun a => (f a).d) (C := fun a => (f a).cap)
    260 hn (fun _ _ _ => wire_bound _) body
  exact ((Flow.word h0).seq loop).seq (Flow.word (read_final (E := E) f (Restrict.input _)))

end GI.RAM.First.Quartic.Inflation.Affine.Digit.Cursor

