module

public import GITheory.LogSquared.Models.Selected

@[expose] public section

/-!
# The recognition test can precede the alternating-family decision
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open PowerCode
variable [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] [DecidableEq T] {u : List T}

theorem success (c : CoverFacts) (main : GI.CFSG) (hu : ∀ x, x ∈ u)
    {a : Answer u.length} (he : scan u = some a) : Ready hu a := by
  have : Fact a.1.val.p.Prime := ⟨a.1.fits.2.1⟩
  have : NeZero a.1.val.a := ⟨Nat.ne_of_gt a.1.fits.2.2.1⟩
  let _ := build a.1.val.p a.1.val.a
  have hv := try_sound hu a.1 (selected he)
  exact ⟨hv,dispatched c main hu a.1.fits (elements a.1.val.p a.1.val.a)
    (size _ _) a.2 hv.1 hv.2.1⟩

theorem miss (main : GI.CFSG) (hu : ∀ x, x ∈ u) (hun : u.length = Nat.card T)
    (he : scan u = none) : Cheap T ∨ GI.Simple.NaturalAlternating T := by
  apply or_iff_not_imp_right.mpr
  intro ha
  have h := scan_spec main ha hu hun
  rwa [he] at h

end GI.LogSquared.Models

