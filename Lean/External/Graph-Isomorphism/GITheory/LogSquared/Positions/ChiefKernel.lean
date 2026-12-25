module

public import GITheory.LogSquared.Positions.CentralCore
public import GITheory.Group.Simple.Conjugation

@[expose] public section

/-!
# A nonabelian minimal normal subgroup inside the kernel modulo the center
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}

open Subgroup
open scoped GI.Linear
variable [Finite V] [IsSimpleGroup T] [Group.IsPerfect T] {p : J →* T}

variable (c : Critical p)
include c

omit [Finite V] [Group.IsPerfect T] in
theorem Critical.quotient_map :
    ∃ q : (J ⧸ center J) →* T, Function.Surjective q ∧
      (∀ g, q (QuotientGroup.mk' (center J) g) = p g) ∧ q.ker ≠ ⊥ := by
  let π := QuotientGroup.mk' (center J)
  obtain ⟨q,hq⟩ := Simple.descend π (QuotientGroup.mk'_surjective _) p
    (by rw [QuotientGroup.ker_mk']; exact c.center_ker)
  refine ⟨q,?_,hq,?_⟩
  · intro t
    obtain ⟨g,rfl⟩ := c.onto t
    exact ⟨_,hq g⟩
  intro hb
  apply c.strict_kernel
  intro g hg
  apply (QuotientGroup.eq_one_iff g).mp
  have hm : π g ∈ q.ker := MonoidHom.mem_ker.mpr ((hq g).trans hg)
  exact hb.le hm

theorem Critical.centerless_socle
    (M : Subgroup (J ⧸ center J)) [M.Normal] (hm : ¬ IsMulCommutative M) :
    Subgroup.centralizer (M : Set (J ⧸ center J)) = ⊥ := by
  let π := QuotientGroup.mk' (center J)
  have hs := QuotientGroup.mk'_surjective (center J)
  let N := M.comap π
  let C := Subgroup.centralizer (M : Set (J ⧸ center J))
  have e (L : Subgroup (J ⧸ center J)) : (L.comap π).map π = L := by
    rw [map_comap_eq,MonoidHom.range_eq_top.mpr hs,top_inf_eq]
  have hb (L : Subgroup J) : ⁅L,N⁆ ≤ center J ↔ ⁅L.map π,M⁆ = ⊥ := by
    have he : N.map π = M := e M
    have hu := (Subgroup.map_eq_bot_iff (⁅L,N⁆) (f := π)).symm
    rw [map_commutator,he,show π.ker = center J from QuotientGroup.ker_mk' _] at hu
    exact hu
  have hn : ¬ ⁅N,N⁆ ≤ center J := by
    rw [hb,e]
    exact fun he => hm (le_centralizer_iff_isMulCommutative.mp
      (commutator_eq_bot_iff_le_centralizer.mp he))
  have hle : C.comap π ≤ π.ker := by
    rw [QuotientGroup.ker_mk']
    apply c.central_mod N hn
    rw [hb,e,commutator_eq_bot_iff_le_centralizer]
  exact (e C).symm.trans ((Subgroup.map_eq_bot_iff _).mpr hle)

end Test

end GI.LogSquared.Positions
end

