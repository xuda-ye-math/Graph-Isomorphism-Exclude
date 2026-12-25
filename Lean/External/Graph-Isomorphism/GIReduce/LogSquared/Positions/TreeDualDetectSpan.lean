module

public import GIReduce.LogSquared.Positions.TreeDualDetectIndex

@[expose] public section

/-! # Accepted elements themselves generate the exact high subgroup -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
open Function Subgroup GI.RadicalFree GI.LogSquared.Models
open scoped _root_.Classical
variable {G H : Type} [Group G] [Group H] {b : ℕ}

variable {I : Type} {E : Subgroup G} [E.Normal] {A : I → Subgroup G}
namespace Components
variable [Finite G] (c : Components b E A)
include c

theorem accepts (i : I) (x : A i) (h : x ∉ center (A i)) :
    Large b (twice x.val) := by
  have n := (nest (c.sub i x.property)).trans (c.invariant i)
  have e : twice x.val = A i := by
    apply le_antisymm (bound x.property n)
    apply touch (c.size i) n
    intro k
    apply h
    exact mem_center_iff.mpr fun y => Subtype.ext
      (mem_centralizer_iff.mp (k y.property) _ (self x.val)).symm
  rw [e]
  exact c.size i

theorem span_list (l : List G) (hl : ∀ x, x ∈ l ↔ Large b (twice x)) :
    listGroup l = E := by
  have h (i : I) (x : A i) (hx : x ∉ center (A i)) : x.val ∈ listGroup l :=
    subset_closure ((hl _).mpr (c.accepts i x hx))
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) (c.span.ge.trans (iSup_le ?_))
  · intro x hx
    exact ((hl x).mp hx).inside c.small (self x)
  intro i
  have he : ∃ y : A i, y ∉ center (A i) := by
    by_contra! w
    exact (c.size i).moves (le_centralizer_iff_isMulCommutative.mpr
      (center_eq_top_iff.mp ((eq_top_iff' _).mpr w)))
  obtain ⟨y,hy⟩ := he
  intro g hg
  let x : A i := ⟨g,hg⟩
  by_cases hx : x ∈ center (A i)
  · have hm : x*y ∉ center (A i) := by
      intro t
      have he := (center (A i)).mul_mem ((center (A i)).inv_mem hx) t
      rw [inv_mul_cancel_left] at he
      exact hy he
    exact ((listGroup l).mul_mem_cancel_right (h i y hy)).mp (h i (x*y) hm)
  exact h i x hx
end Components

end GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
end
