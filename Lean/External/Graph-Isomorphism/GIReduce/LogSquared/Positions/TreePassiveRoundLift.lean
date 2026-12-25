module

public import GIReduce.LogSquared.Positions.TreePassiveRoundCentral
public import GITheory.LogSquared.Classical.Ladder

@[expose] public section

/-!
# A lift meeting every central fiber generates the entire perfect cover
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.LogSquared.Models Function Subgroup Discrepancy
variable {T : Type} [Group T] {p w : ℕ}

open scoped commutatorElement

theorem cover_surjects {H G : Type} [Group H] [Group G] [Group.IsPerfect H]
    (q : H →* T) (hz : q.ker ≤ center H) (π : G →* H)
    (hs : Surjective (q.comp π)) : Surjective π := by
  have lifts (x : H) : ∃ a : G, ∃ z ∈ center H, π a * z = x := by
    obtain ⟨a,ha⟩ := hs (q x)
    refine ⟨a,(π a)⁻¹*x,hz ?_,mul_inv_cancel_left _ _⟩
    rw [MonoidHom.mem_ker,map_mul,map_inv,show q (π a) = _ from ha,inv_mul_cancel]
  have h : commutator H ≤ π.range := by
    rw [commutator_def]
    apply commutator_le.mpr
    intro x _ y _
    obtain ⟨a,z,hz,rfl⟩ := lifts x
    obtain ⟨b,w,hw,rfl⟩ := lifts y
    have h1 : ⁅z,π b * w⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp hz _).symm
    have h2 : ⁅π a,w⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp hw _)
    rw [commutatorElement_mul_left_eq_conj_mul,h1,mul_one,mul_inv_cancel,one_mul,
      commutatorElement_mul_right_eq_mul_conj,h2,mul_one,mul_inv_cancel_right]
    exact ⟨⁅a,b⁆,map_commutatorElement π a b⟩
  rw [Group.IsPerfect.commutator_eq_top] at h
  exact MonoidHom.range_eq_top.mp (top_unique h)

end Passive

end Mixed
end GI.LogSquared.Positions
end

