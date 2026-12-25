module

public import GIReduce.LogSquared.Positions.TreePassiveRoundUnipotent

@[expose] public section

/-!
# Use a flag for the perfect subgroup itself, without permuting its constituents
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Function Subgroup GI.FiniteAlgebra Movement
variable {B E V : Type} [Group B] [Field E] [AddCommGroup V] [Module E V]
    (ρ : LinearRight E B V) (Y D : Subgroup B) {n : ℕ} (L : Flag ρ Y n)
    (silent : ∀ j : Fin n, Silent ρ D (L.term j.castSucc) (L.term j.succ))

theorem defect_absorbed (F R : Subgroup B) [F.Normal] [R.Normal] [Group.IsPerfect F] :
    ⁅F,R⁆ ≤ ⁅⁅F,R⁆,F⁆ := by
  let D := ⁅⁅F,R⁆,F⁆
  let q := QuotientGroup.mk' D
  have h : ⁅⁅F.map q,R.map q⁆,F.map q⁆ = ⊥ := by
    rw [← map_commutator,← map_commutator,Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk']
  have _ : Group.IsPerfect (F.map q) := Group.IsPerfect.map _
  have hs : ⁅F,R⁆.map q = ⊥ := by
    rw [map_commutator]
    conv_lhs => lhs; rw [← commutator_eq_self (H := F.map q)]
    apply commutator_commutator_eq_bot_of_rotate h
    rw [commutator_comm (R.map q)]
    exact h
  have ht := (Subgroup.map_eq_bot_iff _).mp hs
  rw [QuotientGroup.ker_mk'] at ht
  exact ht

theorem defect_vanish (F R : Subgroup B) [F.Normal] [R.Normal] [Group.IsPerfect F]
    {X : Type} [Group X] (f : F →* X)
    (hc : ∀ x ∈ R.subgroupOf F, ∀ y, Commute (f x) (f y)) :
    ⁅F,R⁆.subgroupOf F ≤ f.ker := by
  have hm : ⁅R.subgroupOf F,(⊤ : Subgroup F)⁆ ≤ f.ker := by
    apply commutator_le.mpr
    intro x hx y _
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact hc x hx y
  have hu : ⁅F,R⁆ ≤ ⁅R.subgroupOf F,(⊤ : Subgroup F)⁆.map F.subtype := by
    rw [map_commutator,Subgroup.map_top,subtype_range]
    refine (defect_absorbed F R).trans (commutator_mono ?_ le_rfl)
    intro x hx
    exact ⟨⟨x,commutator_le_left _ _ hx⟩,commutator_le_right F R hx,rfl⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := hu (show x.val ∈ ⁅F,R⁆ from hx)
  exact (F.subtype_injective he : y = x) ▸ hm hy

end Passive

end Mixed
end GI.LogSquared.Positions
end

