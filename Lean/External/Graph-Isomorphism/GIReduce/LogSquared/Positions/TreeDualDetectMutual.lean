module

public import GIReduce.LogSquared.Positions.TreeDualDetectSmall

@[expose] public section

/-! # A large cover and a mutually normalizing subgroup -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
open Function Subgroup GI.RadicalFree GI.LogSquared.Models
open scoped _root_.Classical
variable {G H : Type} [Group G] [Group H] {b : ℕ}

open scoped commutatorElement

theorem stable {N A : Subgroup G} (h : N ≤ normalizer (A : Set G)) : ⁅N,A⁆ ≤ A := by
  apply commutator_le.mpr
  intro n hn a ha
  exact A.mul_mem (le_normalizer_iff.mp h n hn a ha) (A.inv_mem ha)

theorem Large.absorb [Finite G] {A N : Subgroup G} (u : Large b A)
    (h : N ≤ normalizer (A : Set G)) (k : A ≤ normalizer (N : Set G))
    (e : ¬ A ≤ centralizer (N : Set G)) : A ≤ N := by
  have _ : Group.IsPerfect A := u.full
  have _ : (N.subgroupOf A).Normal := normal_subgroupOf_of_le_normalizer k
  apply subgroupOf_eq_top.mp
  apply (u.alternative (N.subgroupOf A)).resolve_left
  intro hc
  have i : ⁅A,N⁆ ≤ A := (commutator_comm A N).le.trans (stable h)
  have c : ⁅A,N⁆ ≤ centralizer (A : Set G) := by
    intro x hx
    have t : (⟨x,i hx⟩ : A) ∈ center A := hc (stable k hx)
    exact mem_centralizer_iff.mpr fun y hy =>
      congrArg Subtype.val (mem_center_iff.mp t ⟨y,hy⟩)
  have s := commutator_eq_bot_iff_le_centralizer.mpr c
  have s' : ⁅⁅N,A⁆,A⁆ = ⊥ := by rw [commutator_comm N A,s]
  have eq := commutator_commutator_eq_bot_of_rotate s s'
  rw [commutator_eq_self] at eq
  exact e (commutator_eq_bot_iff_le_centralizer.mp eq)

theorem Large.moves [Finite G] {A : Subgroup G} (u : Large b A) :
    ¬ A ≤ centralizer (A : Set G) := by
  intro h
  have _ := Group.isSolvable_of_comm
    (le_centralizer_iff_isMulCommutative.mp h).is_comm.comm
  exact u.outside Small.of_solvable

end GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
end
