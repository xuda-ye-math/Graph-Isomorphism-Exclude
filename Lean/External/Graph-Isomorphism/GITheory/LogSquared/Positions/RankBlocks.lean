module

public import GITheory.LogSquared.Positions.BlockImage
public import GITheory.Group.Linear.Orbit.Transitive
public import GITheory.LogSquared.Positions.RankPermutation
public import GITheory.LogSquared.Positions.RankRules

@[expose] public section

/-!
# One prescribed summand sees all coordinates surviving on the block kernel
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace RankBlocks
open Module
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]
    {J : Subgroup (V ≃ₗ[E] V)} {m : ℕ} (B : Linear.Blocks J m)
    (hi : Linear.Irreducible J.subtype) (i : Fin m)
include hi

theorem dimension [FiniteDimensional E V] :
    finrank E V = m * finrank E (B.space i) := by
  have h (j) : finrank E (B.space j) = finrank E (B.space i) := by
    obtain ⟨g,hg⟩ := B.transitive hi j i
    exact (B.transport g hg).finrank_eq
  rw [B.coordinates.finrank_eq,finrank_pi_fintype]
  simp [h]

theorem fixed_kernel {T : Type} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    (p : J →* T) (h : B.perm.ker.map p = ⊤) :
    (B.restrict i).ker ≤ (p.comp (B.fixer i).subtype).ker := by
  obtain ⟨j,_,hj⟩ := Test.kernel_case B p h
  obtain ⟨g,hg⟩ := B.transitive hi i j
  intro a ha
  have hm : g*a.val*g⁻¹ ∈ B.fixer j := by
    change B.perm (g*a.val*g⁻¹) j = j
    rw [map_mul,map_mul,map_inv,Equiv.Perm.mul_apply,
      Equiv.Perm.inv_eq_iff_eq.mpr hg.symm,Equiv.Perm.mul_apply,
      show B.perm a.val i = i from a.property,hg]
  let u : B.fixer j := ⟨_,hm⟩
  have hu : u ∈ (B.restrict j).ker := by
    apply MonoidHom.mem_ker.mpr
    apply LinearEquiv.ext
    intro x
    let e := B.transport g hg
    change e (B.restrict i a (e.symm x)) = x
    rw [MonoidHom.mem_ker.mp ha]
    exact e.apply_symm_apply x
  have hq : p (g*a.val*g⁻¹) = 1 := hj hu
  rw [map_mul,map_mul,map_inv,mul_inv_eq_one] at hq
  exact (mul_eq_left.mp hq)

end RankBlocks

end GI.LogSquared.Positions
end

