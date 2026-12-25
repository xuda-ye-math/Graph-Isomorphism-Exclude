module

public import GITheory.Algebra.Finite.Regular

@[expose] public section

/-!
# Unit lifting and cyclic right submodules

A right ideal is a submodule over the opposite ring. The same correction
works for a right ideal, the kernel of a surjective ring map and the
right annihilator of a module element. The target ring need not carry a
separate algebra structure.
-/

namespace GI.FiniteAlgebra

open MulOpposite

variable (F : Type*) [Field F] {A B : Type*} [Ring A] [Ring B]
  [Algebra F A] [Module.Finite F A]

include F in
theorem unit_mod_rightIdeal (J : Submodule Aᵐᵒᵖ A) (a : A)
    (h : Submodule.span Aᵐᵒᵖ {a} ⊔ J = ⊤) :
    ∃ u : Aˣ, (u : A) - a ∈ J := by
  have h₁ : (1 : A) ∈ Submodule.span Aᵐᵒᵖ {a} ⊔ J := h.symm ▸ Submodule.mem_top
  obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp h₁
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [smul_eq_mul_unop] at he
  obtain ⟨z,hz⟩ := stable_range_one F a
  obtain ⟨u,hu⟩ := hz b.unop
  refine ⟨u,?_⟩
  rw [hu, corrected, add_sub_cancel_left, ← eq_sub_of_add_eq' he]
  exact J.smul_mem (op z) hy

include F in
theorem units_surjective (π : A →+* B) (hπ : Function.Surjective π) (u : Bˣ) :
    ∃ v : Aˣ, π (v : A) = (u : B) := by
  obtain ⟨a,ha⟩ := hπ u
  obtain ⟨b,hb⟩ := hπ (u⁻¹ : Bˣ)
  obtain ⟨z,hz⟩ := stable_range_one F a
  obtain ⟨v,hv⟩ := hz b
  refine ⟨v,?_⟩
  rw [hv, corrected, map_add, map_mul, map_sub, map_mul, map_one, ha, hb, Units.mul_inv,
    sub_self, zero_mul, add_zero]

variable {V : Type*} [AddCommGroup V] [Module Aᵐᵒᵖ V] (v w : V)

def unitOrbit (A : Type*) [Ring A] [Module Aᵐᵒᵖ V] (v : V) : Set V :=
  {z | ∃ u : Aˣ, op (u : A) • v = z}

omit [Algebra F A] [Module.Finite F A] in
theorem corrected_smul (a b z : A) (ha : op a • v = w) (hb : op b • w = v) :
    op (corrected a b z) • v = w := by
  rw [corrected, op_add, add_smul, op_mul, mul_smul, op_sub, sub_smul, op_one, one_smul,
    op_mul, mul_smul, ha, hb, sub_self, smul_zero, add_zero]

omit [Algebra F A] [Module.Finite F A] in
theorem orbit_eq_of_unit (u : Aˣ) (hu : op (u : A) • v = w) :
    unitOrbit A v = unitOrbit A w := by
  subst w
  ext z
  constructor
  · rintro ⟨b,rfl⟩
    refine ⟨u⁻¹*b,?_⟩
    rw [← mul_smul, ← op_mul, Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]
  · rintro ⟨b,rfl⟩
    exact ⟨u*b,by rw [Units.val_mul, op_mul, mul_smul]⟩

include F in
theorem cyclic_eq_iff_unit :
    Submodule.span Aᵐᵒᵖ {v} = Submodule.span Aᵐᵒᵖ {w} ↔ ∃ u : Aˣ, op (u : A) • v = w := by
  constructor
  · intro h
    have h₁ : w ∈ Submodule.span Aᵐᵒᵖ {v} := h.symm ▸ Submodule.mem_span_singleton_self _
    have h₂ : v ∈ Submodule.span Aᵐᵒᵖ {w} := h ▸ Submodule.mem_span_singleton_self _
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp h₁
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp h₂
    obtain ⟨z,hz⟩ := stable_range_one F a.unop
    obtain ⟨u,hu⟩ := hz b.unop
    exact ⟨u,by rw [hu]; exact corrected_smul v w _ _ _ ha hb⟩
  · rintro ⟨u,hu⟩
    apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      exact ⟨op (↑u⁻¹ : A),by rw [← hu, ← mul_smul, ← op_mul, Units.mul_inv, op_one, one_smul]⟩
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      exact ⟨op (u : A),hu⟩

include F in
theorem cyclic_eq_iff_orbit :
    Submodule.span Aᵐᵒᵖ {v} = Submodule.span Aᵐᵒᵖ {w} ↔ unitOrbit A v = unitOrbit A w := by
  rw [cyclic_eq_iff_unit F]
  constructor
  · rintro ⟨u,hu⟩
    exact orbit_eq_of_unit v w u hu
  · intro h
    have hw : w ∈ unitOrbit A w := ⟨1,by rw [Units.val_one, op_one, one_smul]⟩
    rw [← h] at hw
    exact hw

end GI.FiniteAlgebra
