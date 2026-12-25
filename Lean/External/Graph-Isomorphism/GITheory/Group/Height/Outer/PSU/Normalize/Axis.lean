module

public import GITheory.Group.Height.Outer.PSU.Levi.Kernel
public import GITheory.Group.Height.Outer.PSU.Matrix.Groups
public import GITheory.Group.Height.Outer.PSU.Recognize.Center

@[expose] public section

/-!
# The normalizer of a projective root group

A scalar multiple of a root element fixing a nonzero vector has
scalar one. Thus a projective conjugacy between nonidentity root
elements already gives an exact matrix relation. The image of their
difference from the identity recovers the isotropic axis.
-/

namespace GI.Height.OuterBudget.Unitary.Levi

open Subgroup

variable {F ι T : Type*} [Field F] [StarRing F] [Fintype ι] [Group T]

theorem scaled_fixed {u c : F} (hu : Admissible (0 : ι → F) u)
    {v : V ι F} (hv : v ≠ 0) (he : v = c • (shift 0 u hu).val v) :
    c = 1 := by
  rw [Recognize.root_action] at he
  by_cases h : v.1 = 0
  · rw [h, mul_zero, zero_smul, add_zero] at he
    exact smul_left_injective _ hv (he.symm.trans (one_smul F v).symm)
  have ha := congrArg Prod.fst he
  simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, mul_zero, add_zero] at ha
  exact mul_right_cancel₀ h (ha.symm.trans (one_mul _).symm)

theorem exact_axis {g : SU ι F} {u v : F} (hu : u ≠ 0)
    (ha : Admissible (0 : ι → F) u) (hb : Admissible (0 : ι → F) v)
    (he : g * shift 0 u ha = shift 0 v hb * g) : g ∈ parabolic ι F := by
  have hw := congrArg (fun a : SU ι F => a.val (f ι F)) he
  simp only [mul_apply, Recognize.root_action, map_add, map_smul, f, mul_one] at hw
  let c := u⁻¹ * (v * front g)
  have hc : g.val (e ι F) = c • e ι F := by
    apply smul_right_injective _ hu
    dsimp only
    rw [smul_smul, show u * c = v * front g from mul_inv_cancel_left₀ hu _]
    exact add_left_cancel hw
  refine ⟨c, ?_, hc⟩
  intro h
  rw [h, zero_smul] at hc
  exact e_ne (g.val.injective (hc.trans (map_zero _).symm))

variable (q : SU ι F →* T) (hk : q.ker ≤ center (SU ι F)) {z : F} (hz : star z ≠ z)

include hk hz in
theorem axis_of_projective {g : SU ι F} {u v : F} (hu : u ≠ 0)
    (ha : Admissible (0 : ι → F) u) (hb : Admissible (0 : ι → F) v)
    (he : q (g * shift 0 u ha) = q (shift 0 v hb * g)) : g ∈ parabolic ι F := by
  let a := g * shift 0 u ha
  let b := shift 0 v hb * g
  have hc : a * b⁻¹ ∈ q.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, show q a = q b from he, mul_inv_cancel]
  obtain ⟨c, _, hs⟩ := central_scalar hz _ (hk hc)
  have hw (w : V ι F) : a.val w = c • b.val w := by
    rw [← hs, mul_apply a b⁻¹, inv_apply]
  have h := hw (e ι F)
  simp only [a, b, mul_apply, shift_e] at h
  have hn : g.val (e ι F) ≠ 0 :=
    fun h₀ => e_ne (g.val.injective (h₀.trans (map_zero _).symm))
  have ht := scaled_fixed hb hn h
  apply exact_axis hu ha hb
  apply Subtype.ext
  apply LinearEquiv.ext
  intro w
  exact (hw w).trans (by rw [ht, one_smul])

include hk hz in
theorem of_normalizes {g : SU ι F} (hg : q g ∈ normalizer (root q)) :
    g ∈ parabolic ι F := by
  obtain ⟨u,hu,hs⟩ := Hermitian.skew hz
  have ha : Admissible (0 : ι → F) u := Recognize.skew_admissible hs
  have hm : q (shift 0 u ha) ∈ root q := ⟨u,ha,rfl⟩
  obtain ⟨v,hb,h⟩ := (mem_root q _).mp ((mem_normalizer_iff.mp hg _).mp hm)
  apply axis_of_projective q hk hz hu ha hb
  rw [map_mul, map_mul, h, inv_mul_cancel_right]

end GI.Height.OuterBudget.Unitary.Levi
