module

public import GIMachine.First.Restrict.Suffix
public import GIMachine.Driver.Stack
public import GIMachine.Graph.Rooted.Formula.Iterate
public import GIMachine.Graph.Rooted.Formula.Tabulate

@[expose] public section

/-!
# Framed fields on the bit machine

A sequence of fields is a concatenation of driver frames. Reading a
symbolically indexed field takes polynomial work in the index and the
original word length. The loop state never exceeds the input length.
-/

namespace GI.RAM.Quartic.Aligned.Common

open Formula First

def fields (l : List Bits) : Bits := l.flatMap Driver.frame

namespace Fields

def skip (w : Bits) := (afterFields w 1).drop (field w 0)
def first (w : Bits) := Restrict.before (afterFields w 1) (skip w)

def walk (w : Bits) : ℕ → Bits
  | 0 => w
  | t+1 => skip (walk w t)

def read (w : Bits) (i : ℕ) := first (walk w i)

theorem skip_frame (w tail : Bits) : skip (Driver.frame w ++ tail) = tail := by
  rw [skip,Driver.frame_word,List.append_assoc,Restrict.after_one,field_zero,List.drop_left]

theorem first_frame (w tail : Bits) : first (Driver.frame w ++ tail) = w := by
  rw [first,skip_frame,Driver.frame_word,List.append_assoc,Restrict.after_one,Restrict.before_append]

theorem walk_bound (w : Bits) (i : ℕ) : (walk w i).length ≤ w.length := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [walk,skip,List.length_drop]
    exact (Nat.sub_le _ _).trans ((afterFields_length _ _).trans ih)

theorem walk_fields (l : List Bits) (i : ℕ) :
    walk (fields l) i = fields (l.drop i) := by
  induction i generalizing l with
  | zero => rw [walk,List.drop_zero]
  | succ i ih =>
    rw [walk,ih,show l.drop (i+1) = (l.drop i).drop 1 by rw [List.drop_drop]]
    cases l.drop i with
    | nil => rfl
    | cons x xs => exact skip_frame _ _

theorem read_fields (l : List Bits) (i : ℕ) (hi : i < l.length) :
    read (fields l) i = l[i] := by
  rw [read,walk_fields,List.drop_eq_getElem_cons hi]
  exact first_frame _ _

variable {α : Type} {Γ : Context α} {w tail : α → Bits} {i : α → ℕ}

theorem frame_word (hw : Word Γ w) : Word Γ (fun a => Driver.frame (w a)) :=
  (hw.length.put.append hw).congr fun _ => (Driver.frame_word _).symm

theorem skip_word (hw : Word Γ w) : Word Γ (fun a => skip (w a)) :=
  (hw.afterFields (Num.const _ 1)).drop hw.headField

theorem first_word (hw : Word Γ w) : Word Γ (fun a => first (w a)) :=
  Restrict.before_word (hw.afterFields (Num.const _ 1)) (skip_word hw)

theorem split (h : Word Γ (fun a => Driver.frame (w a) ++ tail a)) :
    Word Γ w ∧ Word Γ tail :=
  ⟨(first_word h).congr fun _ => first_frame _ _,(skip_word h).congr fun _ => skip_frame _ _⟩

theorem read_word (hw : Word Γ w) (hi : Num Γ i) :
    Word Γ (fun a => read (w a) (i a)) := by
  apply first_word
  refine Word.iterate (v := fun a j => walk (w a) j) hw hi ?_ hw.length
    (fun _ _ _ => walk_bound _ _)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => walk (w z.1) z.2)
  exact skip_word (Word.input Δ none)

theorem indexed {l : α → List Bits} (hl : Word Γ (fun a => fields (l a)))
    (hi : Num Γ i) (hb : ∀ a, i a < (l a).length) :
    Word Γ (fun a => (l a)[i a]'(hb a)) :=
  (read_word hl hi).congr fun a => read_fields _ _ (hb a)

theorem tabulate {n : α → ℕ} {f : ∀ a, Fin (n a) → Bits}
    (hn : Num Γ n) (hf : Word (Γ.bindFin n) (fun z => f z.1 z.2)) :
    Word Γ (fun a => fields (List.ofFn (f a))) := by
  refine (Word.tabulateFin hn (f := fun a i => Driver.frame (f a i)) (frame_word hf)).congr ?_
  intro a
  rw [fields,List.flatMap_def,List.map_ofFn]
  rfl

end Fields
end GI.RAM.Quartic.Aligned.Common
