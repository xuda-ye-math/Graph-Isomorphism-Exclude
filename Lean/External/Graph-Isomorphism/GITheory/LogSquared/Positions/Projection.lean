module

public import GITheory.LogSquared.Positions.Commute
public import GITheory.Group.Simple.NormalImages
public import GITheory.Group.Simple.Factors

@[expose] public section

/-!
# Reducing a simple quotient to one matrix projection through a central kernel
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Named
variable {G I : Type} [Group G] (A : Named G I)

variable {H T : Type} [Group H] [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    (b : H →* G) (p : H →* T) (hp : Function.Surjective p) (hk : b.ker ≤ p.ker)

include hp hk in
theorem kills_central {x : H} (hx : b x ∈ Subgroup.center G) : p x = 1 := by
  have h : p x ∈ Subgroup.center T := by
    apply Subgroup.mem_center_iff.mpr
    intro t
    obtain ⟨y,rfl⟩ := hp t
    have he : (y*x)*(x*y)⁻¹ ∈ b.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_mul,
        Subgroup.mem_center_iff.mp hx (b y),mul_inv_cancel]
    have hm := MonoidHom.mem_ker.mp (hk he)
    rwa [map_mul,map_inv,map_mul,map_mul,mul_inv_eq_one] at hm
  rwa [Simple.center_bot,Subgroup.mem_bot] at h

include hp hk in
theorem one_projection [Fintype I] (hc : A.Central) :
    ∃ i, ∀ x, (∀ v, (A.action i).act (b x) v = v) → p x = 1 := by
  let q := fun i => (A.action i).vectors.toPerm.comp b
  have he (i : I) (x : H) :
      x ∈ (q i).ker ↔ ∀ v, (A.action i).act (b x) v = v := by
    change (A.action i).vectors.toPerm (b x) = 1 ↔ _
    rw [← inv_eq_one]
    exact ⟨fun h v => ((A.action i).vectors.inv_toPerm_apply (b x) v).symm.trans
      (DFunLike.congr_fun h v),fun h => Equiv.Perm.ext fun v =>
        ((A.action i).vectors.inv_toPerm_apply (b x) v).trans (h v)⟩
  have hkill : (⨅ i ∈ Set.univ, (q i).ker) ≤ p.ker := by
    intro x hx
    apply kills_central b p hp hk
    exact hc _ fun i => (he i x).mp
      (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hx i) (Set.mem_univ _))
  obtain ⟨i,_,hi⟩ := Simple.factors_kernel p hp q Set.univ (Set.finite_univ) hkill
  exact ⟨i,fun x h => hi ((he i x).mpr h)⟩

end Named

end GI.LogSquared.Positions
end

