module

public import GIE.WL.Diagonal
public import GIE.Selection.Core

@[expose] public section

/-! # One ordinary expansion from the least eligible diagonal class -/

noncomputable section
namespace GIE.Parameters

open GI GIE.Pieces GIE.Boundary GIE.Closure
open GIE.Selection (connected W)
open scoped Classical

variable {n t b k : ℕ} {A : Piece n}

def roots (A : Piece n) (t k : ℕ) (x : Fin n) :=
  A.mark x ∨ ∃ h : A.interior x, WL.leastClass (W A) t k ⟨x,h⟩

def region (A : Piece n) (t k : ℕ) (x : Subtype A.inside) :=
  ordinary (A.graph.induce {z | A.inside z}) t (fun y => roots A t k y.val) x

/-- A disconnected root denotes the forest of the original components.
The only expansion at an ordinary node takes place on the whole piece. -/
def expansion (A : Piece n) (t k : ℕ) : Cut n where
  piece := A
  core x := if connected A then ∃ h : A.inside x, region A t k ⟨x,h⟩ else A.mark x
  seed x h := by
    split
    · exact ⟨A.sub _ h,seed _ (.inl h)⟩
    · exact h
  sub x h := by
    split at h
    · exact h.choose
    · exact A.sub x h

theorem root_eq (A : Piece n) (t k : ℕ) : roots A t k = Selection.seeds A t k := by
  funext x
  apply propext
  apply or_congr_right
  exact ⟨fun ⟨h,w⟩ => (WL.chosen (A := A) ⟨x,h⟩).mpr w,
    fun w => ⟨w.1.1,(WL.chosen (A := A) ⟨x,w.1.1⟩).mp w⟩⟩

theorem expansion_eq (A : Piece n) (t k : ℕ) : expansion A t k = Selection.core A t k := by
  simp only [expansion,Selection.core,Cut.mk.injEq,true_and]
  funext x
  split
  · apply propext
    unfold region
    rw [root_eq]
    exact ⟨fun ⟨h,v⟩ => ⟨h,(Selection.ordinary_domain _ _ _ ⟨x,h⟩).mpr v⟩,
      fun ⟨h,v⟩ => ⟨h,(Selection.ordinary_domain _ _ _ ⟨x,h⟩).mp v⟩⟩
  · rfl

theorem pick_iff (A : Piece n) (t k : ℕ) :
    (∃ x, WL.qualifies (W A) t k x) ↔ (∃ x, Selection.admits A t k x) :=
  ⟨fun ⟨x,v⟩ => ⟨x.val,(WL.test x).mpr v⟩,
   fun ⟨x,v⟩ => ⟨⟨x,v.1⟩,(WL.test (A := A) ⟨x,v.1⟩).mp v⟩⟩

end GIE.Parameters
