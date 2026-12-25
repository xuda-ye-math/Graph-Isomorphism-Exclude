module

public import GIReduce.Bound.Height.Second.Denominator

@[expose] public section

/-!
# The late computation returns the actual paired upper answer

The input groups of the old two-copy job are saturated by the old
denominator. After saturation by the transported first part, the
old denominator is redundant. Both representatives are unchanged.
The resulting target and required reply lengths therefore agree
with the early paired request.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Layer

variable {d : ℕ} {j : Internal d} (F : Frame j) (B : Slice j.base)
    (hb : j.cover.denominator ≤ B.group) (hk : B.group ≤ F.kernel)
    (z : GeneratorCoset F.Fiber)

def packedInput (hk : B.group ≤ F.kernel) (z : GeneratorCoset F.Fiber) :=
  F.numberedFiber.pack (F.pairedInput B hk z)

theorem packedInput_group :
    listGroup (F.packedInput B hk z).generators =
      (listGroup z.generators).map F.numberedFiber.action.rangeRestrict ⊔ F.copyDenominator B := by
  change listGroup (compressWith F.numberedFiber.member
    ((z.generators ++ F.pairedRels B hk).map F.numberedFiber.action.rangeRestrict)) = _
  rw [listGroup_compressWith F.numberedFiber.member_spec,listGroup_map,listGroup_append,
    Subgroup.map_sup,F.pairedRels_eq,copyDenominator,Numbered.read_ker]

theorem packedInput_rep :
    (F.packedInput B hk z).rep = F.numberedFiber.action.rangeRestrict z.rep := rfl

private theorem extend_solutions {J : TopBase d} (L : Slice J)
    (u : GeneratorCoset J.cover.group) :
    (L.extended u).solutions = RightSet (listGroup u.generators ⊔ L.group) u.rep := by
  rw [GeneratorCoset.solutions,Slice.extended,Service.Domain.reduce_eq,listGroup_append,L.generated]

variable (U : Slice (F.originalPair z).base) (hu : U.group = F.copyDenominator B)

include hb hu in
theorem repacked (v : GeneratorCoset F.Fiber) :
    (U.extended (F.packedInput (Slice.start j.base) F.bundled_start.inside v)).solutions =
      (F.packedInput B hk v).solutions := by
  apply (extend_solutions _ _).trans
  change RightSet (listGroup (F.packedInput (Slice.start j.base) F.bundled_start.inside v).generators ⊔
    (show Subgroup F.PairedGroup from U.group))
    (F.packedInput (Slice.start j.base) F.bundled_start.inside v).rep =
    RightSet (listGroup (F.packedInput B hk v).generators) (F.packedInput B hk v).rep
  have he : (show Subgroup F.PairedGroup from U.group) = F.copyDenominator B := hu
  have hl : F.copyDenominator (Slice.start j.base) ≤ F.copyDenominator B :=
    F.copyDenominator_mono hb
  rw [F.packedInput_group,F.packedInput_group,F.packedInput_rep,F.packedInput_rep,
    he]
  erw [sup_assoc,sup_eq_right.mpr hl]
  rfl

include hb hu in
theorem replay_target (h : (F.originalPair z).cover.denominator ≤ U.group) :
    (U.upperRequest h).target = (F.pairedRequest B hb hk z).target :=
  congrArg₂ (fun X Y : Set F.PairedGroup => X ∩ Y)
    (F.repacked B hb hk z U hu z) (F.repacked B hb hk z U hu F.diagonalCoset)

include hb hu in
theorem replay_good (h : (F.originalPair z).cover.denominator ≤ U.group)
    (r : (U.upperRequest h).Reply) (hr : (U.upperRequest h).Good r) :
    (F.pairedRequest B hb hk z).Good r :=
  ⟨hr.1.trans (F.replay_target B hb hk z U hu h),hr.2⟩

theorem replay_early (r : (F.originalPair z).Reply)
    (hr : (((F.originalFrame z).partSlice (some false)).upperRequest
      (F.originalFrame z).leftover_full).Good r) :
    (F.pairedRequest (F.partSlice (some false)) F.leftover_full
      ((F.partSlice_le _).trans F.witnessSlice_le) z).Good r :=
  F.replay_good _ _ _ z _ (F.original_part z _) _ r hr

end GI.Faithful.Ordinary.Frame
