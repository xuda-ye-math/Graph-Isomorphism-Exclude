module

public import GIReduce.LogSquared.Positions.TreeDualSlotData
public import GITheory.Group.Simple.NormalImages

@[expose] public section

/-! # A finite normal-generation test for a large central cover -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
open Function Subgroup GI.RadicalFree GI.LogSquared.Models
open scoped _root_.Classical
variable {G H : Type} [Group G] [Group H] {b : ℕ}

structure Large (b : ℕ) (G : Type) [Group G] : Prop where
  size : 2^b < Nat.card (Central G)
  generate : ∀ x : G, x ∉ center G → normalClosure {x} = ⊤

namespace Large
variable (u : Large b G)
include u

theorem alternative (N : Subgroup G) [N.Normal] : N ≤ center G ∨ N = ⊤ := by
  by_cases hn : N ≤ center G
  · exact Or.inl hn
  obtain ⟨x,hx,hc⟩ := Set.not_subset.mp hn
  exact Or.inr (top_unique ((u.generate x hc).ge.trans
    (normalClosure_le_normal (Set.singleton_subset_iff.mpr hx))))

theorem simple [Finite G] : IsSimpleGroup (Central G) := by
  let q := QuotientGroup.mk' (center G)
  have hn : Nontrivial (Central G) := Finite.one_lt_card_iff_nontrivial.mp
    ((Nat.one_le_two_pow).trans_lt u.size)
  refine ⟨?_⟩
  intro N hN
  rcases u.alternative (N.comap q) with h|h
  · left
    apply (eq_bot_iff_forall _).mpr
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (center G) y
    exact fun hx => (QuotientGroup.eq_one_iff _).mpr (h hx)
  · right
    apply comap_injective (QuotientGroup.mk'_surjective (center G))
    exact h.trans (comap_top _).symm

theorem perfect [Finite G] : Group.IsPerfect (Central G) := by
  let _ := u.simple
  apply Simple.perfect_of_nonabelian
  intro hc
  let _ : CommGroup (Central G) := { (inferInstance : Group (Central G)) with
    mul_comm := hc.is_comm.comm }
  have _ : IsCyclic (Central G) := IsSimpleGroup.isCyclic
  have e := (QuotientGroup.mk' (center G)).isMulCommutative_of_isCyclic_of_ker_le_center
    (QuotientGroup.ker_mk' _).le
  obtain ⟨x,hx⟩ := exists_ne (1 : Central G)
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (center G) x
  apply hx
  exact (QuotientGroup.eq_one_iff _).mpr ((center_eq_top_iff.mpr e).ge (mem_top x))

end Large

end GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
end
