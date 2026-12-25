module

public import GITheory.LogSquared.Positions.CoreOrder
public import GITheory.LogSquared.Positions.Motion

@[expose] public section

/-!
# One quarter of the space moves in the noncentral class-two case
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}

open GI.Linear Subgroup
open scoped GI.Linear
variable [Finite V] [IsSimpleGroup T] [Group.IsPerfect T] {p : J →* T}
    (c : Critical p) {A F : Subgroup J} [A.Normal] [F.Normal]
    (h : Linear.Core A F) (hf : ¬ F ≤ center J)
include c h

open scoped commutatorElement
include hf

omit h [A.Normal] in
theorem Critical.bracket {g : J} (hg : g ∉ center J) :
    ∃ y ∈ F, ⁅g,y⁆ ≠ 1 := by
  by_contra! hx
  apply hg
  apply c.centralizer_le F hf
  exact mem_centralizer_iff.mpr fun y hy =>
    (commutatorElement_eq_one_iff_mul_comm.mp (hx y hy)).symm

theorem Critical.half [FiniteDimensional E V] {g : J} (hg : g ∈ F) (hne : g ≠ 1) :
    2 * finrank E (fixedSpace g) ≤ finrank E V := by
  by_cases hz : g ∈ center J
  · rw [c.central_fixed hz hne]; simp
  obtain ⟨y,hy,hy'⟩ := c.bracket hf hz
  have ha := c.scalar_center h (h.comm (commutator_mem_commutator hg hy))
  have he := twice g y
  rw [c.central_fixed ha hy'] at he
  simpa using he

theorem Critical.quarter [FiniteDimensional E V] {g : J} (hne : g ≠ 1) :
    4 * finrank E (fixedSpace g) ≤ 3 * finrank E V := by
  by_cases hz : g ∈ center J
  · rw [c.central_fixed hz hne]; simp
  obtain ⟨y,hy,hy'⟩ := c.bracket hf hz
  have hm : ⁅g,y⁆ ∈ F := F.mul_mem (‹F.Normal›.conj_mem y hy g) (F.inv_mem hy)
  have := c.half h hf hm hy'
  have := twice g y
  omega

theorem Critical.fixed_power [Finite E] {g : J} (hne : g ≠ 1) :
    Nat.card (fixedSpace g) ^ 4 ≤ Nat.card V ^ 3 := by
  let _ : Module.Finite E V := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := E) (V := fixedSpace g),Module.natCard_eq_pow_finrank (K := E) (V := V),
    ← pow_mul,← pow_mul,mul_comm _ 4,mul_comm _ 3]
  exact Nat.pow_le_pow_right Nat.card_pos (c.quarter h hf hne)

end Test

end GI.LogSquared.Positions
end

