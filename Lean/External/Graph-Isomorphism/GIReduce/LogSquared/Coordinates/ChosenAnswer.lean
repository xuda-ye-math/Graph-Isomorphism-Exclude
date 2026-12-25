module

public import GIReduce.LogSquared.Coordinates.NativeCriterion

@[expose] public section

/-! # Name the successful scan result without any arbitrary witness -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Affine GI.LogSquared.Models

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (a : C.activeSlots)
    (f : refineSlot C a = true)

def chosenAnswer (f : refineSlot C a = true) : Answer (table C a).rows.length :=
  (outcome C a).get (by
    obtain ⟨_,v,hv,_⟩ := (refine_iff C a).mp f
    rw [hv]
    rfl)

theorem chosenSome : outcome C a = some (chosenAnswer C a f) :=
  (Option.some_get _).symm

theorem chosenOther : (chosenAnswer C a f).1.val.p ≠ p := by
  obtain ⟨_,v,hv,hp⟩ := (refine_iff C a).mp f
  exact (Option.some.inj (hv.symm.trans (chosenSome C a f))) ▸ hp

end GI.LogSquared.Coordinates.Native
end
