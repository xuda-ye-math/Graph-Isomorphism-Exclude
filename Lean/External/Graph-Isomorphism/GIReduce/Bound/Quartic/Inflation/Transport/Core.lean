module

public import GIReduce.Bound.Small.Faithful

@[expose] public section

/-!
# Equalizer traversal with a supplied singleton operation

The subset action only needs to describe how the active positions move.
The leaf operation may use anchors from a larger faithful action.
-/

namespace GI.Position.Equalizer

open Batches

variable {G S : Type} [Group G] [Group S] {q : ℕ} (w : S →* Wreath G (Fin q))
    (leaf : Fin q → GeneratorCoset (S × S) → Option (GeneratorCoset (S × S)))

def customStep (f : Finset (Fin q) → GeneratorCoset (S × S) → Report (S × S))
    (I : Finset (Fin q)) (p : GeneratorCoset (S × S)) : Report (S × S) :=
  if I.card = 0 then ⟨some p,1⟩
  else if h : I.card = 1 then ⟨leaf (Tables.Subset.Domain.single I h) p,1⟩
  else split w f I ((Faithful.Positions.numbers q).first I (I.card/2)) p

def customCompute (test : List (S × S) → S × S → Bool) :
    ℕ → Finset (Fin q) → GeneratorCoset (S × S) → Report (S × S)
  | 0, _, p => ⟨some (compact test p),1⟩
  | n+1, I, p => reduce test (customStep w leaf (customCompute test n) I (compact test p))

variable {w} {P : Type} [Fintype P] [DecidableEq P]

theorem compute_eq_customCompute (R : Domain w P) (test : List (S × S) → S × S → Bool)
    (n : ℕ) :
    compute R (Faithful.Positions.numbers q) test n =
      customCompute w (fun i => single R.action (R.anchor i)) test n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext I p
    rw [compute, customCompute, ih]
    rfl

end GI.Position.Equalizer
