module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Kernel

@[expose] public section

/-!
# Short preimage certificates

This file establishes existence independently of how a split search
produces the lists. The terminal algorithms themselves accept explicit
generators, so no enumeration is part of their computation.
-/

namespace GI.Vector.Homogeneous.Relative

open GI.Tables GI.Faithful

variable {p d u w t : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (A : Relative N u w t)
    (C : Split.Cyclic A.top.ker d u)

def liftList (l : List N.G) (hl : listGroup l = A.preimage C) : A.LiftList C :=
  ⟨N.domain.reduce l, (N.domain.reduce_eq l).trans hl, N.domain.reduce_bound l⟩

theorem lifts_exist : Nonempty (A.LiftList C) := by
  let K := A.preimage C
  let _ := Fintype.ofFinite K
  have he : listGroup (Finset.univ.toList : List K) = ⊤ := by
    apply top_unique
    exact fun g _ => Subgroup.subset_closure (by simp)
  refine ⟨A.liftList C (Finset.univ.toList.map K.subtype) ?_⟩
  rw [listGroup_map,he,Subgroup.map_top,Subgroup.subtype_range]

/-- When the entire kernel is cyclic, the input list of kernel
generators already supplies the full preimage. -/
def rootList (h : C.D = ⊤) : A.LiftList C := by
  apply A.liftList C A.roots
  rw [A.relative_kernel,preimage,cyclicGroup,h,Subgroup.map_top,Subgroup.subtype_range]
  rfl

end GI.Vector.Homogeneous.Relative
