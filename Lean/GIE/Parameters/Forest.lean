module

public import GIE.Parameters.Rule
public import GIE.Parameters.Criterion
public import GIE.Search.Pins

@[expose] public section

/-! # A machine-independent specification of the successful forest -/

noncomputable section
namespace GIE.Parameters

open GI GIE.Pieces GIE.Boundary GIE.Closure GIE.Trees
open GIE.Selection (connected W)
open scoped Classical

variable {n t b k : ℕ} {A : Piece n}

/-- Definition A.1. Only the induced graphs, the canonical stable
colors, the tuple-existence condition, and ordinary closures enter.
The tag of a component merely designates it once. -/
inductive Approved (t b k : ℕ) : Piece n → Prop where
  | node (A : Piece n)
      (pick : connected A → (∃ x, A.interior x) → ∃ x, WL.qualifies (W A) t k x)
      (width : ∀ j, (expansion A t k).first j → amount ((expansion A t k).rim j) ≤ b)
      (below : ∀ j, (expansion A t k).first j → Approved t b k ((expansion A t k).child j)) :
      Approved t b k A

def root (F : SimpleGraph (Fin n)) : Piece n :=
  ⟨F,fun _ => [],fun _ => True,fun _ => False,fun _ _ => trivial⟩

theorem valid_iff : Approved t b k A ↔ Valid t b k A := by
  constructor
  · intro h
    induction h with
    | node A p w _ ih =>
      rw [expansion_eq] at w ih
      exact .node A (fun g e => (pick_iff _ _ _).mp (p g e)) w ih
  · intro h
    induction h with
    | node A p w _ ih =>
      rw [← expansion_eq] at w ih
      exact .node A (fun g e => (pick_iff _ _ _).mpr (p g e)) w ih

theorem root_iff {F : SimpleGraph (Fin n)} :
    Approved t b k (root F) ↔ Works (Search.bare F) t b k := valid_iff

theorem test_iff {F : SimpleGraph (Fin n)} (h : k ≠ 0) :
    Approved t b k (root F) ↔ (Search.bare F).Pass b t k :=
  root_iff.trans (works_iff h)

end GIE.Parameters
