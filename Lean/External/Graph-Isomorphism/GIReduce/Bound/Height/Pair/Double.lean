module

public import GIReduce.Bound.Height.Pair.Fiber

@[expose] public section

/-!
# Independent kernel factors in the two-copy group

Both copies of each subgroup below the frame kernel can be
generated separately. The same construction handles the new
denominator and the kernel of the paired frame.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Service GI.Faithful.Layer

variable {d : ℕ} {j : Internal d} (F : Frame j)
    (M : Subgroup j.cover.group) (hm : M ≤ F.kernel)

def doubled := (M.prod M).subgroupOf F.Fiber

theorem doubled_iff (x : F.Fiber) :
    x ∈ F.doubled M ↔ F.fiberLeft x ∈ M ∧ F.fiberRight x ∈ M := Iff.rfl

instance doubled_normal [M.Normal] : (F.doubled M).Normal := by
  unfold doubled
  infer_instance

include hm in
theorem doubled_le : M.prod M ≤ F.Fiber := by
  intro x hx
  exact (F.fiber_iff x).mpr (F.kernel.mul_mem (hm hx.1) (F.kernel.inv_mem (hm hx.2)))

theorem doubled_generated (hm : M ≤ F.kernel) (s : List j.cover.group) (hs : listGroup s = M) :
    listGroup (productGenerators s s) ≤ F.Fiber :=
  (listGroup_product s s).le.trans (by rw [hs]; exact F.doubled_le M hm)

def doubledList (hm : M ≤ F.kernel) (s : List j.cover.group) (hs : listGroup s = M) :=
  liftList F.Fiber (productGenerators s s) (F.doubled_generated M hm s hs)

theorem doubled_length (s : List j.cover.group) (hs : listGroup s = M) :
    (F.doubledList M hm s hs).length = s.length + s.length := by
  simp [doubledList,liftList_length,productGenerators]

theorem doubled_eq (s : List j.cover.group) (hs : listGroup s = M) :
    listGroup (F.doubledList M hm s hs) = F.doubled M := by
  rw [doubledList,liftList_eq,listGroup_product,hs]
  rfl

variable (B : Slice j.base) (hB : B.group ≤ F.kernel)

def pairedMap : F.Fiber →* B.cover.denote × B.cover.denote :=
  (B.cover.project.comp F.fiberLeft).prod (B.cover.project.comp F.fiberRight)

theorem pairedMap_ker :
    (F.pairedMap B).ker = F.doubled B.group := by
  ext x
  have he (g : j.cover.group) : B.cover.project g = 1 ↔ g ∈ B.group :=
    QuotientGroup.eq_one_iff _
  exact (Prod.ext_iff.trans (and_congr (he _) (he _)))

def pairedRels (hB : B.group ≤ F.kernel) : List F.Fiber :=
  F.doubledList B.group hB B.gens B.generated

theorem pairedRels_eq : listGroup (F.pairedRels B hB) = (F.pairedMap B).ker :=
  (F.doubled_eq B.group hB B.gens B.generated).trans (F.pairedMap_ker B).symm

theorem pairedRels_length : (F.pairedRels B hB).length ≤ j.degree^2+j.degree^2 :=
  (F.doubled_length B.group hB B.gens B.generated).le.trans (Nat.add_le_add B.length B.length)

end GI.Faithful.Ordinary.Frame
