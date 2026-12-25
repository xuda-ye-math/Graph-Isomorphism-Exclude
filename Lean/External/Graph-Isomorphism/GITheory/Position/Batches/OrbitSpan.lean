module

public import GITheory.Position.Batches.Maps

@[expose] public section

/-!
# Projective cyclic spans and their transport

The cyclic span uses all chosen lifts of the complement subgroup. A
corrected map transports this whole span to the corresponding target
whenever conjugation transports the subgroup. Scalar factors in either
product have no effect on membership.
-/

namespace GI.Position.Batches.Context

open Module MulOpposite

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  (D : Context F H V C) (Y : Subgroup H) (x : V)

def orbitSpan : Submodule F V :=
  Submodule.span F {z | ∃ g ∈ Y, D.action.act g x = z}

theorem mem_orbitSpan {g : H} (hg : g ∈ Y) : D.action.act g x ∈ D.orbitSpan Y x :=
  Submodule.subset_span ⟨g,hg,rfl⟩

theorem source_mem : x ∈ D.orbitSpan Y x := Submodule.subset_span ⟨1,Y.one_mem,D.one x⟩

theorem move_factor (g h : H) (u : Cˣ) :
    ∃ a : Fˣ, D.move g u (D.action.act h x) =
      (a : F) • D.action.act (g⁻¹*h*g) (D.move g u x) := by
  obtain ⟨c,hc⟩ := D.action.act_mul h g
  obtain ⟨d,hd⟩ := D.action.act_mul g (g⁻¹*h*g)
  have he : D.action.act g (D.action.act h x) =
      (↑c⁻¹ : F) • ((d : F) • D.action.act (g⁻¹*h*g) (D.action.act g x)) := by
    rw [← hd, ← mul_assoc, mul_inv_cancel_left, hc, ← mul_smul, Units.inv_mul, one_smul]
  refine ⟨c⁻¹*d,?_⟩
  rw [move_apply,move_apply,he,D.commutes,Units.val_mul,mul_smul,smul_comm (op u.val),
    smul_comm (op u.val)]

theorem orbitSpan_le {Y' : Subgroup H} {g : H} (u : Cˣ)
    (hy : ∀ h ∈ Y, g⁻¹*h*g ∈ Y') :
    (D.orbitSpan Y x).map (D.move g u).toLinearMap ≤ D.orbitSpan Y' (D.move g u x) := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨h,hh,rfl⟩
  obtain ⟨a,ha⟩ := D.move_factor x g h u
  change D.move g u (D.action.act h x) ∈ D.orbitSpan Y' (D.move g u x)
  rw [ha]
  exact (D.orbitSpan _ _).smul_mem _ (D.mem_orbitSpan Y' _ (hy h hh))

theorem orbitSpan_map {Y' : Subgroup H} {g : H} (u : Cˣ)
    (hy : ∀ h ∈ Y, g⁻¹*h*g ∈ Y') (hy' : ∀ k ∈ Y', g*k*g⁻¹ ∈ Y) :
    (D.orbitSpan Y x).map (D.move g u).toLinearMap = D.orbitSpan Y' (D.move g u x) := by
  apply le_antisymm (D.orbitSpan_le Y x u hy)
  obtain ⟨v,hv⟩ := D.move_inv g u
  have h := D.orbitSpan_le Y' (D.move g u x) (Y' := Y) (g := g⁻¹) v
    (by rw [inv_inv]; exact hy')
  rw [← hv, LinearEquiv.symm_apply_apply] at h
  intro z hz
  exact Submodule.mem_map.mpr ⟨(D.move g u).symm z,
    h (Submodule.mem_map.mpr ⟨z,hz,rfl⟩),(D.move g u).apply_symm_apply z⟩

theorem orbitSpan_preserved (g : H) (hg : g ∈ Y) :
    (D.orbitSpan Y x).map (D.action.act g).toLinearMap = D.orbitSpan Y x := by
  have h (g : H) (hg : g ∈ Y) :
      (D.orbitSpan Y x).map (D.action.act g).toLinearMap ≤ D.orbitSpan Y x := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨k,hk,rfl⟩
    obtain ⟨a,ha⟩ := D.action.act_mul k g
    have he := (D.orbitSpan Y x).smul_mem (↑a⁻¹ : F)
      (D.mem_orbitSpan Y x (Y.mul_mem hk hg))
    rw [ha, ← mul_smul, Units.inv_mul, one_smul] at he
    exact he
  apply le_antisymm (h g hg)
  have hh := Submodule.map_mono (f := (D.action.act g).toLinearMap) (h g⁻¹ (Y.inv_mem hg))
  exact (D.action.subspaces.inv_act _ _).symm.le.trans hh

end GI.Position.Batches.Context
