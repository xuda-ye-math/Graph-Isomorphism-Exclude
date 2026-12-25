module

public import GITheory.LogSquared.Classical.Geometry
public import GITheory.LogSquared.Classical.Chart

@[expose] public section

/-!
# Detecting a nonzero additive functional by translations
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

open Module GI.Height.OuterBudget.Quad
variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] [Module (ZMod p) W]
    [IsScalarTower (ZMod p) F W] [Finite F] [Finite W]
    (P : Plane Q) (hq : Q.polarBilin.Nondegenerate) (hd : 7 ≤ finrank F W)
    (l : Dual (ZMod p) W)

omit [Algebra (ZMod p) F] [IsScalarTower (ZMod p) F W] in
include hq hd in
theorem detect (hl : l ≠ 0) : ∃ h : omegaGroup Q, l (h.val P.u) ≠ 0 := by
  by_contra! hn
  apply hl
  exact LinearMap.ext fun v => (chart P hq hd).span l.toAddMonoidHom.ker
    (fun h => hn h) v

omit [Finite W] [Finite F] [Algebra (ZMod p) F] [IsScalarTower (ZMod p) F W] in
include hq in
theorem one_pair {a b : P.rest} (hne : a ≠ b) :
    ∃ w : P.rest, polar Q b.val w.val - polar Q a.val w.val = 1 := by
  obtain ⟨z,hz⟩ : ∃ z : P.rest, polar Q (b-a).val z.val ≠ 0 := by
    by_contra! hn
    exact hne (sub_eq_zero.mp ((Levi.tail_nondeg P hq).1 (b-a) hn)).symm
  refine ⟨(polar Q (b-a).val z.val)⁻¹ • z,?_⟩
  rw [← polar_sub_left,← Submodule.coe_sub,Submodule.coe_smul,polar_smul_right,
    smul_eq_mul,inv_mul_cancel₀ hz]

theorem slide_rest (c w : P.rest) :
    (slide P hq hd c).val w.val = w.val + (-polar Q c.val w.val) • P.u := by
  rw [slide_apply,polar_comm Q c.val w.val,((P.mem_rest _).mp w.property).1]
  simp

theorem slide_u (c : P.rest) : (slide P hq hd c).val P.u = P.u := by
  simp [slide_apply,polar_self,P.left,((P.mem_rest _).mp c.property).1]

theorem spread (h : omegaGroup Q) (hh : l (h.val P.u) ≠ 0) :
    Separate (fun c : P.rest =>
      l.comp (((h * slide P hq hd c).val.restrictScalars (ZMod p)).toLinearMap)) := by
  intro a b hn
  obtain ⟨w,hw⟩ := one_pair P hq (Ne.symm hn)
  let f (c : P.rest) := l.comp (((h * slide P hq hd c).val.restrictScalars (ZMod p)).toLinearMap)
  have hf (c : P.rest) (z : W) : f c z = l (h.val ((slide P hq hd c).val z)) := rfl
  have same (c : P.rest) : f c P.u = l (h.val P.u) := by rw [hf,slide_u]
  have ne : f b w.val - f a w.val ≠ 0 := by
    rw [hf,hf,← map_sub,← map_sub,slide_rest,slide_rest,add_sub_add_left_eq_sub,
      ← sub_smul,neg_sub_neg,hw,one_smul]
    exact hh
  let r := f a w.val / l (h.val P.u)
  refine ⟨(f b w.val - f a w.val)⁻¹ • (w.val - r • P.u),?_,?_⟩
  · change f a _ = _
    simp [map_sub,map_smul,same,r,div_mul_cancel₀ _ hh]
  change f b _ = _
  simp [map_sub,map_smul,same,r,div_mul_cancel₀ _ hh,inv_mul_cancel₀ ne]

end GI.LogSquared.Classical.Polar
