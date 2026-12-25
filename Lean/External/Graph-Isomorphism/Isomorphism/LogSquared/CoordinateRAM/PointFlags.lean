module

public import Isomorphism.LogSquared.CoordinateRAM.PointLabels

@[expose] public section

/-! # Slot and color tests for the two position filters -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models

namespace RowPoints
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief} [Nontrivial N.V] [DecidableEq P]
    (R : Row C) (c : CoverFacts) (main : GI.CFSG) (O : SlotOrbit C.activePerm)

open scoped _root_.Classical

theorem block_flag (i : C.activeSlots) :
    (R.blockAt c main O i).isSome = true ↔
      if compress C i then ¬ R.large i else ¬ refineSlot C (O.embed (O.kind i)) = true := by
  by_cases h : compress C i
  · rw [ite_eq_left h,Row.blockAt,dite_eq_left h]
    split <;> simp_all only [Option.isSome_none,Option.isSome_some,Bool.false_eq_true,
      not_true_eq_false,not_false_eq_true]
  rw [ite_eq_right h,Row.blockAt,dite_eq_right h,← moving_iff C O c main i]
  split
  · rename_i e
    simp [e]
  · rename_i e
    obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp e
    simp [hx]

def accepted {n : ℕ} (B : Fin 4 → Finset (Fin n)) (x : Fin n) :=
  ∃ b : Atoms.Color, Atoms.pattern B x = b.val ∧ 5 ≤ Fintype.card (Atoms.Atom B b)

theorem mark_flag (i : R.Big) (x : letters C i.val (R.compressed i)) :
    (R.letterAt i x).isSome = true ↔ accepted (R.labels i) x := by
  unfold Row.letterAt
  split
  · rename_i h
    let b : Atoms.Color := ⟨Atoms.pattern (R.labels i) x,h⟩
    dsimp only
    split
    · rename_i k
      exact iff_of_true rfl ⟨b,rfl,k⟩
    · rename_i k
      refine iff_of_false (by simp) ?_
      rintro ⟨d,e,l⟩
      have eq : b = d := Subtype.ext e
      subst d
      exact k l
  · rename_i h
    refine iff_of_false (by simp) ?_
    rintro ⟨b,e,_⟩
    exact h (e.symm ▸ b.property)

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
