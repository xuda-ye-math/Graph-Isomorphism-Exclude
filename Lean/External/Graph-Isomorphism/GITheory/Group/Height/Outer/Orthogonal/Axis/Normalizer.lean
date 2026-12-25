module

public import GITheory.Group.Height.Outer.Orthogonal.Projective
public import GITheory.Group.Height.Outer.Orthogonal.Recognize.Axis

@[expose] public section

/-!
# Normalizers of the projective translation groups

A shift stabilizing a line fixes that line pointwise. A central
factor in a lifted conjugacy can therefore be discarded on this line.
The common fixed space identifies the axis of each conjugate group.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal Subgroup

variable {F Z T : Type*} [Field F] [AddCommGroup Z] [Module F Z] [Group T]
    [Finite F] [Finite Z] {R : QuadraticForm F Z} (hr : Regular R)

theorem shift_eigen_fixed {x : Z} {v : Model F Z} {c : F}
    (he : (shift hr x).val v = c • v) : (shift hr x).val v = v := by
  by_cases hb : v.1.2 = 0
  · by_cases hz : v.2 = 0
    · simp [shift_apply,move,hb,hz,Prod.ext_iff]
    have h : v.2 = c • v.2 := by simpa [shift_apply,move,hb] using congrArg Prod.snd he
    rw [he,smul_left_injective F hz (h.symm.trans (one_smul F _).symm),one_smul]
  have h : v.1.2 = c * v.1.2 := congrArg (fun w : Model F Z => w.1.2) he
  rw [he,mul_right_cancel₀ hb (h.symm.trans (one_mul _).symm),one_smul]

variable (q : Omega R →* T) (hk : q.ker ≤ center (Omega R))

include hk in
theorem translations_normalizer_iff (g : Omega R) :
    q g ∈ normalizer (translations hr q) ↔ g ∈ axis R := by
  constructor
  · intro hg
    have h : ∀ x, (shift hr x).val (g.val (left F Z)) = g.val (left F Z) := by
      intro x
      have hm : q (shift hr x) ∈ translations hr q := ⟨x,rfl⟩
      have hn := (mem_normalizer_iff.mp ((normalizer (translations hr q : Set T)).inv_mem hg) _).mp hm
      rw [inv_inv,← map_inv,← map_mul,← map_mul] at hn
      obtain ⟨y,hy⟩ := (mem_translations hr q _).mp hn
      let k := g⁻¹ * shift hr x * g * (shift hr y)⁻¹
      have hker : k ∈ q.ker := MonoidHom.mem_ker.mpr (by
        unfold k
        rw [map_mul,map_inv,hy,mul_inv_cancel])
      obtain ⟨c,_,hc⟩ := central_scalar hr k (hk hker)
      apply shift_eigen_fixed hr (c := c)
      have he := congrArg g.val (hc (left F Z))
      unfold k at he
      rw [← mul_apply,← mul_assoc,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,
        ← shift_neg,mul_apply,shift_left,mul_apply,map_smul] at he
      exact he
    have hv := fixed_by_shifts hr h
    refine ⟨_,?_,hv⟩
    intro hz
    have he := g.val.injective (hv.trans (by rw [hz,zero_smul,map_zero]))
    simp [left] at he
  intro hg
  rw [← map_H]
  exact (H hr).le_normalizer_map q ⟨_,Recognize.axis_normalizes hr hg,rfl⟩

include hk in
theorem conj_translations_eq_iff (g h : Omega R) :
    (translations hr q).map (MulAut.conj (q g)).toMonoidHom =
      (translations hr q).map (MulAut.conj (q h)).toMonoidHom ↔
      ∃ c : F, c ≠ 0 ∧ g.val (left F Z) = c • h.val (left F Z) := by
  have hn : AxisRoot hr q g = AxisRoot hr q h ↔
      q (h⁻¹*g) ∈ normalizer (translations hr q) := by
    rw [mem_normalizer_iff_map_conj_eq]
    change _ ↔ AxisRoot hr q (h⁻¹*g) = translations hr q
    have hi := Subgroup.map_injective (f := (MulAut.conj (q h)).toMonoidHom)
      (MulAut.conj (q h)).injective
    conv_rhs => rw [← hi.eq_iff,← axisRoot_mul,mul_inv_cancel_left]
    rfl
  change AxisRoot hr q g = AxisRoot hr q h ↔ _
  rw [hn,translations_normalizer_iff hr q hk,mem_axis]
  constructor
  · rintro ⟨c,hc,he⟩
    have e := congrArg h.val he
    rw [← mul_apply,mul_inv_cancel_left,map_smul] at e
    exact ⟨c,hc,e⟩
  rintro ⟨c,hc,he⟩
  refine ⟨c,hc,?_⟩
  rw [mul_apply,he,map_smul,← mul_apply,inv_mul_cancel]
  rfl

end GI.Height.OuterBudget.Quad
