module

public import GIReduce.LogSquared.Coordinates.RowDigits

@[expose] public section
set_option Elab.async false
set_option backward.proofsInPublic true

/-! # Explicit axes of a refined coordinate row -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.Vector.Affine GI.LogSquared.Models
open GI.Vector.Coordinates.Decompose.Effective
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] [DecidableEq P] (C : N.Chief)

namespace Physical
variable (c : CoverFacts) (main : GI.CFSG)


abbrev Axis := ((C.activeSlots × Fin 4) ⊕ C.otherSlots) ⊕ C.activeSlots

def axes : List (Axis C) :=
  C.axes.map Sum.inl ++ C.activeRows.map Sum.inr

omit [Nontrivial N.V] in
theorem axes_spec : Listing (axes C) := by
  classical
  have full : ∀ i, i ∈ axes C := by
    rintro (i | j)
    · exact List.mem_append_left _ (List.mem_map_of_mem (C.axes_spec.full i))
    exact List.mem_append_right _ (List.mem_map_of_mem (C.activeRows_spec.full j))
  refine ⟨List.nodup_iff_length_dedup_eq.mpr ?_,full⟩
  have hu : (axes C).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun i => List.mem_toFinset.mpr (full i)
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup _),List.toFinset_dedup,hu,Finset.card_univ]
  simp [Axis,axes,C.axes_spec.length,C.activeRows_spec.length]

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

def extra (i : C.activeSlots) :=
  let _ := C.fieldEquality
  let _ := finrank_pos_iff.mp ((simpleSlots C).positive i)
  let _ : Nontrivial (Fourth N.powerBase.K (C.movingSpace i)) :=
    finrank_pos_iff.mp (by rw [Frame.FourthPower.dimension]; exact pow_pos ((simpleSlots C).positive i) _)
  lineDigit ((refined C c main).rows i) (Combine.inhabited _)

def radix : Axis C → ℕ
  | .inl (.inl (i,_)) => (active C i).count
  | .inl (.inr j) => C.lineCount j
  | .inr i => (extra C c main i).count

end Physical

end GI.LogSquared.Coordinates.Native
end
