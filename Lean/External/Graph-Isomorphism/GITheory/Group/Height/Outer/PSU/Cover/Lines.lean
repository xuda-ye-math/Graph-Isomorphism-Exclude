module

public import GITheory.Group.Height.Outer.PSU.Normalize.Stabilizer
public import Mathlib.Algebra.Group.Subgroup.Pointwise

@[expose] public section

/-!
# The isotropic lines represented by conjugate roots

The stabilizer computation identifies two conjugate root groups exactly
when their final columns span the same line. This description also
transports across any automorphism fixing the initial root group.
-/

namespace GI.Height.OuterBudget.Unitary

open scoped Pointwise
open Levi

variable {F ι T : Type*} [Field F] [StarRing F] [Fintype ι] [Group T]
    (q : SU ι F →* T)

/-- The axis can be read off in every central quotient. -/
theorem conj_root_eq_iff (hk : q.ker ≤ Subgroup.center (SU ι F)) {z : F} (hz : star z ≠ z)
    (g h : SU ι F) :
    (root q).map (MulAut.conj (q g)).toMonoidHom =
      (root q).map (MulAut.conj (q h)).toMonoidHom ↔
    ∃ c : F, c ≠ 0 ∧ g.val (0,0,1) = c • h.val (0,0,1) := by
  have he : (root q).map (MulAut.conj (q g)).toMonoidHom =
      (root q).map (MulAut.conj (q h)).toMonoidHom ↔ q (h⁻¹*g) ∈ Subgroup.normalizer (root q) := by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq,map_mul,map_inv,map_mul,map_inv]
    change MulAut.conj (q g) • root q = MulAut.conj (q h) • root q ↔
      ((MulAut.conj (q h))⁻¹ * MulAut.conj (q g)) • root q = root q
    rw [mul_smul,inv_smul_eq_iff]
  rw [he,Levi.mem_normalizer q hk hz]
  constructor
  · rintro ⟨c,hc,hg⟩
    refine ⟨c,hc,?_⟩
    have hh := congrArg h.val hg
    rwa [mul_apply,apply_inv,map_smul] at hh
  rintro ⟨c,hc,hg⟩
  refine ⟨c,hc,?_⟩
  change (h⁻¹*g).val (0,0,1) = c • (0,0,1)
  rw [mul_apply,hg,map_smul,Levi.inv_apply]

theorem map_conj_root (a : MulAut T) (ha : (root q).map a.toMonoidHom = root q)
    {g h : SU ι F} (he : a (q g) = q h) :
    ((root q).map (MulAut.conj (q g)).toMonoidHom).map a.toMonoidHom =
      (root q).map (MulAut.conj (q h)).toMonoidHom := by
  have hh : a.toMonoidHom.comp (MulAut.conj (q g)).toMonoidHom =
      (MulAut.conj (q h)).toMonoidHom.comp a.toMonoidHom := by
    ext t
    change a (q g * t * (q g)⁻¹) = q h * a t * (q h)⁻¹
    rw [map_mul,map_mul,map_inv,he]
  rw [Subgroup.map_map,hh,← Subgroup.map_map,ha]

end GI.Height.OuterBudget.Unitary
