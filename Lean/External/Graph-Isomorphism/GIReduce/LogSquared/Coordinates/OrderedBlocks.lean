module

public import GIReduce.LogSquared.Coordinates.BlockImage

@[expose] public section

/-! # Order small alternating and unreplaced whole blocks by the active scan -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.Vector.Affine GI.LogSquared.Models



variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief}

open Equiv GI.Vector.Source
variable [Nontrivial N.V] [DecidableEq P]

namespace Row
variable (R : Row C)

variable (c : CoverFacts) (main : GI.CFSG)
    (O : SlotOrbit C.activePerm)

open scoped _root_.Classical



def blockAt (i : C.activeSlots) : Option (R.Blocks c main O) :=
  if h : compress C i then
    if k : R.large i then none else some (.inl ⟨⟨i,k⟩,h⟩)
  else if e : (moving C O c main).rows i = none then some (.inr ⟨i,h,e⟩) else none

def blockList := C.activeRows.filterMap (R.blockAt c main O)

theorem listed (x : R.Blocks c main O) : x ∈ R.blockList c main O := by
  apply List.mem_filterMap.mpr
  rcases x with ⟨⟨i,k⟩,h⟩ | ⟨i,h,e⟩
  · change ¬ R.large i at k
    exact ⟨i,C.activeRows_spec.full _,by
      rw [blockAt,dite_eq_left h,dite_eq_right k]⟩
  exact ⟨i,C.activeRows_spec.full _,by rw [blockAt,dite_eq_right h,dite_eq_left e]⟩

theorem blockAt_value (i : C.activeSlots) (b : R.Blocks c main O)
    (h : R.blockAt c main O i = some b) : R.underlying c main O b = i := by
  unfold blockAt at h
  split at h <;> split at h <;> cases h <;> rfl

end Row

end GI.LogSquared.Coordinates.Native
end
