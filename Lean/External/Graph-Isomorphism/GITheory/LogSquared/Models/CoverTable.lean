module

public import GITheory.LogSquared.Models.FieldChoice

@[expose] public section

/-!
# Complete lists and equality on central classes
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

variable {G : Type} [Group G]

structure CoverTable (G : Type) where
  rows : List G
  all : ∀ g, g ∈ rows
  unique : rows.Nodup

variable [DecidableEq G]

omit [Group G] [DecidableEq G] in
theorem CoverTable.length [Finite G] (w : CoverTable G) : w.rows.length = Nat.card G := by
  classical
  let _ := Fintype.ofFinite G
  have h : w.rows.toFinset = Finset.univ := Finset.ext fun x => by simp [w.all x]
  rw [← List.toFinset_card_of_nodup w.unique,h,Finset.card_univ,Nat.card_eq_fintype_card]

def CoverTable.central (w : CoverTable G) (a : G) :=
  w.rows.all (fun x => decide (x*a = a*x))

theorem CoverTable.central_iff (w : CoverTable G) (a : G) :
    w.central a = true ↔ a ∈ Subgroup.center G := by
  rw [central,List.all_eq_true,Subgroup.mem_center_iff]
  exact ⟨fun h g => of_decide_eq_true (h g (w.all g)),
    fun h g _ => decide_eq_true (h g)⟩

def CoverTable.equal (w : CoverTable G) : DecidableEq (Central G) :=
  let _ : DecidablePred (· ∈ Subgroup.center G) :=
    fun x => decidable_of_iff (w.central x = true) (w.central_iff x)
  inferInstanceAs (DecidableEq (G ⧸ Subgroup.center G))

variable [DecidableEq T] {u : List T}

def CoverTable.run (w : CoverTable G) (u : List T) : Option (List (T × Central G)) :=
  let _ := w.equal
  compareCover u w.rows

theorem CoverTable.sound (w : CoverTable G) (hu : ∀ x, x ∈ u)
    {R : List (T × Central G)} (hr : w.run u = some R) :
    let _ := w.equal
    ∃ p : G →* T, project R = ⇑p ∧ Function.Surjective p ∧ p.ker = Subgroup.center G ∧
      (∀ t, p (lift R w.rows t) = t) ∧ (∀ t g, g ∈ fiber R w.rows t ↔ p g = t) := by
  let _ := w.equal
  exact compare_sound hu w.all hr

theorem CoverTable.found (w : CoverTable G) (h : Hit u G) :
    ∃ R, w.run u = some R := by
  let _ := w.equal
  obtain ⟨R,hr,_⟩ := h w.rows w.all
  exact ⟨R,hr⟩

end GI.LogSquared.Models

