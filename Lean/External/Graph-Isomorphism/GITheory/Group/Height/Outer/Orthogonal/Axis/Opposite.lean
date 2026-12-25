module

public import GITheory.Group.Height.Outer.Orthogonal.Axis.Normalizer
public import GITheory.Group.Height.Outer.Orthogonal.Axis.Transitive

@[expose] public section

/-!
# Recognizing opposition through translation groups

At a point of the affine chart a translation can stabilize the line
only when its parameter vanishes. Outside the chart, the singular
tail vector supplies a nonzero stabilizing translation unless it is
zero, in which case all translations stabilize the line.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal QuadraticMap Subgroup

variable {F Z T : Type*} [Field F] [AddCommGroup Z] [Module F Z] [Group T]
    [Finite F] [Finite Z] {R : QuadraticForm F Z} (hr : Regular R)
    (q : Omega R →* T) (hk : q.ker ≤ center (Omega R))

include hk in
theorem axisRoot_normalizer_iff (g h : Omega R) :
    q g ∈ normalizer (AxisRoot hr q h) ↔
      ∃ c : F, c ≠ 0 ∧ g.val (h.val (left F Z)) = c • h.val (left F Z) := by
  rw [mem_normalizer_iff_map_conj_eq]
  change (AxisRoot hr q h).map (MulAut.conj (q g)).toMonoidHom = AxisRoot hr q h ↔ _
  rw [← axisRoot_mul]
  exact conj_translations_eq_iff hr q hk (g*h) h

theorem exists_shift_fix (v : Model F Z) (hv : form R v = 0) (hb : v.1.2 = 0) :
    ∃ x : Z, x ≠ 0 ∧ (shift hr x).val v = v := by
  have hz : R v.2 = 0 := by simpa [form,hb] using hv
  have hx : ∃ x : Z, x ≠ 0 ∧ polar R v.2 x = 0 := by
    by_cases h : v.2 = 0
    · let _ : Nontrivial Z := Module.finrank_pos_iff.mp hr.nontrivial
      obtain ⟨x,hx⟩ := exists_ne (0 : Z)
      exact ⟨x,hx,by simp [h]⟩
    exact ⟨v.2,h,by rw [polar_self,hz,smul_zero]⟩
  obtain ⟨x,hx,hp⟩ := hx
  exact ⟨x,hx,by simp [shift_apply,move,hb,hp,Prod.ext_iff]⟩

include hk in
theorem translations_opp_iff (g : Omega R) :
    Opp (translations hr q) (AxisRoot hr q g) ↔ (g.val (left F Z)).1.2 ≠ 0 := by
  constructor
  · intro h hb
    obtain ⟨x,hx,hfix⟩ := exists_shift_fix hr _ (by rw [preserve]; simp [form,left]) hb
    have he := h _ ((mem_translations hr q _).mpr ⟨x,rfl⟩)
      ((axisRoot_normalizer_iff hr q hk _ g).mpr ⟨1,one_ne_zero,
        hfix.trans (one_smul F _).symm⟩)
    apply hx
    apply shift_projective hr q hk
    change q (shift hr x) = q (shift hr 0)
    rw [he,shift_zero,map_one]
  rintro hb _ ⟨x,rfl⟩ hn
  obtain ⟨c,_,he⟩ := (axisRoot_normalizer_iff hr q hk (shift hr x) g).mp hn
  have ht := congrArg Prod.snd (shift_eigen_fixed hr he)
  simp only [shift_apply,move,mul_one,add_eq_left,smul_eq_zero] at ht
  rw [ht.resolve_left hb,shift_zero,map_one]

include hk in
theorem axisRoot_opp_iff (g h : Omega R) :
    Opp (AxisRoot hr q g) (AxisRoot hr q h) ↔
      polar (modelQ R) (g.val (left F Z)) (h.val (left F Z)) ≠ 0 := by
  have he := opp_map_iff (MulAut.conj (q g⁻¹)) (AxisRoot hr q g) (AxisRoot hr q h)
  rw [← axisRoot_mul,← axisRoot_mul,inv_mul_cancel,axisRoot_one] at he
  rw [← he,translations_opp_iff hr q hk,← Recognize.polar_preserve g⁻¹,
    ← mul_apply,← mul_apply,inv_mul_cancel]
  change _ ↔ polar (modelQ R) (left F Z) ((g⁻¹*h).val (left F Z)) ≠ 0
  rw [Recognize.left_pair]

end GI.Height.OuterBudget.Quad
