module

public import GITheory.Group.Height.Outer.PSU.Normalize.Stabilizer

@[expose] public section

/-!
# Recognizing the opposite chart in the quotient

Conjugating a root along an isotropic vector produces a subgroup
of the original normalizer precisely when that vector belongs to
the perpendicular hyperplane. This test uses the group law alone.
-/

namespace GI.Height.OuterBudget.Unitary.Levi

open Subgroup

variable {T : Type*} [Group T] (R : Subgroup T)

abbrev turn (t : T) := R.map (MulAut.conj t).toMonoidHom

theorem turn_mul (s t : T) : turn R (s*t) = turn (turn R t) s := by
  rw [turn, map_mul, turn, turn, Subgroup.map_map]
  rfl

theorem turn_one : turn R 1 = R := by
  rw [turn, map_one]
  exact Subgroup.map_id _

theorem turn_cancel (s : T) : turn (turn R s) s⁻¹ = R := by
  rw [← turn_mul, inv_mul_cancel, turn_one]

theorem turn_after (t : T) (a : MulAut T) :
    R.map (MulAut.conj t * a).toMonoidHom = turn (R.map a.toMonoidHom) t := by
  rw [turn, Subgroup.map_map]
  rfl

theorem turn_preserved (a : MulAut T) (ha : R.map a.toMonoidHom = R)
    (A : Subgroup T) (h : A.map a.toMonoidHom ≤ normalizer R) :
    A ≤ normalizer R := by
  have he : (normalizer R).map a.toMonoidHom = normalizer R := by
    rw [Subgroup.map_equiv_normalizer_eq, ha]
  exact (Subgroup.map_le_map_iff_of_injective
    (show Function.Injective a.toMonoidHom from a.injective)).mp (h.trans_eq he.symm)

variable {F ι : Type*} [Field F] [StarRing F] [Fintype ι]

theorem inv_axis (g : SU ι F) :
    (g⁻¹.val (e ι F)).1 = star ((g.val (e ι F)).1) := by
  have h := preserve g (e ι F) (g⁻¹.val (e ι F))
  rw [apply_inv] at h
  simpa [e, form] using h.symm

theorem conjugate_axis (g : SU ι F) {u : F} (hu : Admissible (0 : ι → F) u) :
    (g * shift 0 u hu * g⁻¹).val (e ι F) =
      e ι F + (u * star (g.val (e ι F)).1) • g.val (e ι F) := by
  rw [mul_apply, mul_apply, Recognize.root_action, map_add, map_smul,
    apply_inv, inv_axis]

variable (q : SU ι F →* T)

theorem perpendicular {g : SU ι F} (hg : (g.val (e ι F)).1 = 0) :
    turn (root q) (q g) ≤ normalizer (root q) := by
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨u,hu,rfl⟩ := (mem_root q t).mp ht
  change q g * q (shift 0 u hu) * (q g)⁻¹ ∈ _
  rw [← map_inv, ← map_mul, ← map_mul]
  apply normalizes
  refine ⟨1, one_ne_zero, ?_⟩
  rw [conjugate_axis, hg, star_zero, mul_zero, zero_smul, add_zero, one_smul]

theorem transverse (hk : q.ker ≤ center (SU ι F)) {z : F} (hz : star z ≠ z)
    {g : SU ι F} (hg : (g.val (e ι F)).1 ≠ 0) :
    ¬ turn (root q) (q g) ≤ normalizer (root q) := by
  intro h
  obtain ⟨u,hu,hs⟩ := Hermitian.skew hz
  have ha : Admissible (0 : ι → F) u := Recognize.skew_admissible hs
  have hx : q (g * shift 0 u ha * g⁻¹) ∈ normalizer (root q) := by
    apply h
    refine ⟨q (shift 0 u ha), ⟨u,ha,rfl⟩, ?_⟩
    rw [map_mul, map_mul, map_inv]
    rfl
  have he := congrArg Prod.fst (ray (of_normalizes q hk hz hx))
  rw [conjugate_axis] at he
  have hn := mul_ne_zero (mul_ne_zero hu (star_ne_zero.mpr hg)) hg
  apply hn
  simpa [e] using he

end GI.Height.OuterBudget.Unitary.Levi
