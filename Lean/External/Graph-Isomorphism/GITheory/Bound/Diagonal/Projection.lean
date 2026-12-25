module

public import GITheory.Bound.Diagonal.Canonical
public import GITheory.Bound.Diagonal.Minimal

@[expose] public section

/-!
# The permutation image of one kernel class

A row kernel is normal inside the top kernel even when the row is
not invariant under the whole group. Quotienting by it gives the
intrinsic image group of the top kernel on the row.
-/

namespace GI.Faithful.Linked.System

variable {G Q I X : Type*} [Group G] [Group Q] (S : System G Q I X)

abbrev null (i : I) : Subgroup S.top.ker := (S.rowKernel i).subgroupOf S.top.ker

instance null_normal (i : I) : (S.null i).Normal where
  conj_mem := by
    intro x hx g
    have ht : S.top g.val = 1 := g.property
    have he := S.conjugate_row (g := g.val⁻¹) (i := i) (h := x.val) hx
    rw [inv_inv,map_inv,ht,inv_one,S.rows.act_one] at he
    exact he

theorem null_le (i j : I) :
    S.null i ≤ S.null j ↔ S.rowKernel i ≤ S.rowKernel j := by
  constructor
  · intro h g hg
    exact h (show (⟨g,hg.1⟩ : S.top.ker) ∈ S.null i from hg)
  exact fun h _ hg => h hg

theorem null_eq (i j : I) :
    S.null i = S.null j ↔ S.rowKernel i = S.rowKernel j := by
  rw [le_antisymm_iff,le_antisymm_iff (a := S.rowKernel i),S.null_le,S.null_le]

abbrev Factor (i : I) := S.top.ker ⧸ S.null i

abbrev coordinate (i : I) := QuotientGroup.mk' (S.null i)

theorem coordinate_ker (i : I) : (S.coordinate i).ker = S.null i := QuotientGroup.ker_mk' _

abbrev supports (i : I) := onClass S.null (S.null i)

theorem supports_iff (i : I) (g : S.top.ker) :
    g ∈ S.supports i ↔ ∀ j, S.rowKernel j ≠ S.rowKernel i → g.val ∈ S.rowKernel j := by
  simp only [supports,onClass_iff,ne_eq,S.null_eq]
  rfl

variable [Finite I]

theorem supported_layer (i : I) (D : Subgroup (S.Factor i)) [Group.IsPerfect D]
    (major : ∀ A : Subgroup (S.Factor i), A.Normal → A ≠ ⊥ → D ≤ A)
    (hmin : ∀ j, S.rowKernel j ≤ S.rowKernel i → S.rowKernel j = S.rowKernel i) :
    D ≤ (S.supports i).map (S.coordinate i) := by
  have hm : ∀ j, S.null j ≤ (S.coordinate i).ker → S.null j = (S.coordinate i).ker := by
    intro j
    rw [S.coordinate_ker,S.null_le,S.null_eq]
    exact hmin j
  have hs := minimal_support (S.coordinate i) D S.null
    (QuotientGroup.mk'_surjective _) major (fun _ => inferInstance) hm
  rw [S.coordinate_ker] at hs
  exact hs

end GI.Faithful.Linked.System
