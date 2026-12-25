module

public import GITheory.Group.Height.Outer.Wilson.Kernel.Basic
public import GITheory.Group.Wilson.Action.Membership
public import GITheory.Group.Wilson.Action.Scale
public import GITheory.Group.Wilson.Action.Torus.Opposite

@[expose] public section

/-!
# Root characters on Wilson's concrete torus

Pull back the multiplier through the two torus coordinates. Each
character is onto, and any two distinct roots of the same sign can
be given arbitrary multipliers simultaneously.
-/

namespace GI.Wilson

variable {F : Type*} [Field F] [CharP F 2] (τ : F ≃+* F)

noncomputable def rootCharacter (i : Fin 16) : H τ →* Fˣ where
  toFun h := charAt τ i ((torusEquiv τ).symm h).1 ((torusEquiv τ).symm h).2
  map_one' := by
    rw [map_one]
    exact charAt_one τ i
  map_mul' h k := by
    rw [map_mul]
    exact charAt_mul τ i _ _ _ _

theorem rootCharacter_eval (i : Fin 16) (a b : Fˣ) :
    rootCharacter τ i (torusEquiv τ (a,b)) = charAt τ i a b := by
  simp only [rootCharacter,MonoidHom.coe_mk,OneHom.coe_mk,MulEquiv.symm_apply_apply]

variable {τ} (hτ : Twist τ)

include hτ in
theorem rootCharacter_opposite (i : Fin 16) (h : H τ) :
    rootCharacter τ (i+8) h = (rootCharacter τ i h)⁻¹ :=
  charAt_opposite hτ i _ _

variable [Finite F]

include hτ in
theorem rootCharacter_pair (i j : Fin 16) (hi : i.val < 8 ↔ j.val < 8) (hne : i ≠ j)
    (u v : Fˣ) :
    ∃ h : H τ, rootCharacter τ i h = u ∧ rootCharacter τ j h = v := by
  obtain ⟨a,b,hu,hv⟩ := charAt_pair_same hτ i j hi hne u v
  exact ⟨torusEquiv τ (a,b),(rootCharacter_eval τ i a b).trans hu,
    (rootCharacter_eval τ j a b).trans hv⟩

include hτ in
theorem rootCharacter_onto (i : Fin 16) : Function.Surjective (rootCharacter τ i) := by
  have partner : ∀ k : Fin 16, ∃ j : Fin 16, (k.val < 8 ↔ j.val < 8) ∧ k ≠ j := by
    decide
  obtain ⟨j,hj,hne⟩ := partner i
  intro u
  obtain ⟨h,hu,_⟩ := rootCharacter_pair hτ i j hj hne u 1
  exact ⟨h,hu⟩

theorem rootCharacter_scale (i : Fin 16) (h : H τ) (a b : F) :
    h.val * elem hτ i a b * h.val⁻¹ =
      elem hτ i ((rootCharacter τ i h).val * a)
        ((rootCharacter τ i h).val * τ (rootCharacter τ i h).val * b) := by
  obtain ⟨⟨u,v⟩,rfl⟩ := (torusEquiv τ).surjective h
  rw [rootCharacter_eval]
  exact Subtype.ext (scale_rootElt hτ i u v a b)

noncomputable def rootData : RootData (H τ) (X hτ) τ where
  twist := hτ
  x := elem hτ
  mul := elem_mul hτ
  first := elem_first hτ
  mem := mem_X_elem hτ
  χ := rootCharacter τ
  scale := rootCharacter_scale hτ
  onto := rootCharacter_onto hτ

theorem rootData_eval (i : Fin 16) (a b : Fˣ) :
    (rootData hτ).χ i (torusEquiv τ (a,b)) = charAt τ i a b :=
  rootCharacter_eval τ i a b

theorem rootData_opposite (i : Fin 16) (h : H τ) :
    (rootData hτ).χ (i+8) h = ((rootData hτ).χ i h)⁻¹ :=
  rootCharacter_opposite hτ i h

theorem rootData_pair (i j : Fin 16) (hi : i.val < 8 ↔ j.val < 8) (hne : i ≠ j)
    (u v : Fˣ) :
    ∃ h : H τ, (rootData hτ).χ i h = u ∧ (rootData hτ).χ j h = v :=
  rootCharacter_pair hτ i j hi hne u v

end GI.Wilson
