module

public import GITheory.LogSquared.Positions.CoreTuple
public import GITheory.Group.Semisimple.CentralProjection

@[expose] public section

/-!
# The remaining central quotient has trivial solvable radical
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}

open Subgroup
open scoped GI.Linear

variable {p : J →* T} [IsSimpleGroup T] [Group.IsPerfect T]
    (c : Critical p)
include c

omit [IsSimpleGroup T] [Group.IsPerfect T] in
theorem Critical.center_ker : center J ≤ p.ker :=
  (center_le_centralizer (p.ker : Set J)).trans c.kernel

omit [Group.IsPerfect T] in
theorem Critical.strict_kernel : ¬ p.ker ≤ center J := by
  intro hk
  have ht : (⊤ : Subgroup J) ≤ p.ker := by
    apply le_trans _ c.kernel
    apply le_centralizer_iff.mpr
    rw [coe_top,centralizer_univ]
    exact hk
  obtain ⟨t,ht'⟩ := exists_ne (1 : T)
  obtain ⟨g,rfl⟩ := c.onto t
  exact ht' (ht (mem_top g))

variable [Finite V] [Finite E]

theorem Critical.radical (hfail : ¬ Sees p 14) : RadicalFree (J ⧸ center J) := by
  obtain ⟨A,F,ha,_,hf,h⟩ := Linear.Core.exists_for J
  have he : F ≤ center J := by
    by_contra hn
    exact hfail (c.class_two h hn)
  apply RadicalFree.quotient
  intro N _ _
  have hn : N ≤ Subgroup.centralizer (F : Set J) :=
    le_centralizer_iff.mpr (he.trans (center_le_centralizer _))
  exact (h.solvable_le N hn).trans (c.scalar_center h)

omit [Finite E] in
theorem Critical.central_mod (N : Subgroup J) [N.Normal]
    (hn : ¬ ⁅N,N⁆ ≤ center J) (L : Subgroup J) (hl : ⁅L,N⁆ ≤ center J) :
    L ≤ center J := by
  apply le_trans _ (c.centralizer_le _ hn)
  apply commutator_eq_bot_iff_le_centralizer.mp
  rw [commutator_comm]
  have he : ⁅⁅L,N⁆,N⁆ = ⊥ := commutator_eq_bot_iff_le_centralizer.mpr (hl.trans (center_le_centralizer (N : Set J)))
  apply commutator_commutator_eq_bot_of_rotate
  · rwa [commutator_comm N L]
  exact he

end Test

end GI.LogSquared.Positions
end

