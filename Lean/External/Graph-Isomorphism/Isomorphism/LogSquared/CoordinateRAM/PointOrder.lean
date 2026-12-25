module

public import Isomorphism.LogSquared.CoordinateRAM.PointNative

@[expose] public section

/-! # The native position list has no repeated slots or letters -/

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

theorem blocks_unique : (R.blockList c main O).Nodup := by
  refine List.Nodup.filterMap ?_ C.activeRows_spec.nodup
  intro i j b hi hj
  exact (R.blockAt_value c main O i b hi).symm.trans (R.blockAt_value c main O j b hj)

theorem origin (i : R.Big) (x : letters C i.val (R.compressed i)) (z : R.Marked)
    (h : R.letterAt i x = some z) :
    z.1.1 = i ∧ z.2.val.val = x.val := by
  unfold Row.letterAt at h
  split at h
  · dsimp only at h
    split at h
    · cases h
      exact ⟨rfl,rfl⟩
    · contradiction
  · contradiction

theorem site_of_member (i : C.activeSlots) (z : R.Marked) (h : z ∈ R.markedAt i) :
    z.1.1.val = i := by
  unfold Row.markedAt at h
  split at h
  · obtain ⟨x,_,hx⟩ := List.mem_filterMap.mp h
    exact congrArg Subtype.val (origin R _ x z hx).1
  · contradiction

theorem band_unique (i : C.activeSlots) : (R.markedAt i).Nodup := by
  unfold Row.markedAt
  split
  · refine List.Nodup.filterMap ?_ (List.nodup_finRange _)
    intro x y z hx hy
    exact Fin.ext ((origin R _ x z hx).2.symm.trans (origin R _ y z hy).2)
  · exact List.nodup_nil

theorem marks_unique : R.marks.Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => band_unique R i,?_⟩
  apply C.activeRows_spec.nodup.imp
  intro i j h z hi hj
  exact h ((site_of_member R i z hi).symm.trans (site_of_member R j z hj))

theorem positions_unique : (R.rawPositions c main O).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨(blocks_unique R c main O).map Sum.inl_injective,
    (marks_unique R).map Sum.inr_injective,?_⟩
  intro z hx w hy h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hy
  contradiction

theorem position_order :
    (R.positionOrder c main O).positions = R.rawPositions c main O :=
  (positions_unique R c main O).dedup

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
