module

public import GITheory.Group.Wilson.Action.Long.Span
public import GITheory.Group.Wilson.Action.Membership

@[expose] public section

/-!
# Generation by the simple roots and their opposites

The four generating root groups are indexed by 0, 7, 8 and 15.
When the field has at least four elements, torus commutators
account for all first parameters of the simple short group.
The square calculation then puts this entire root group in the
derived subgroup. The Weyl action transports the conclusion.
-/

namespace GI.Wilson

open scoped commutatorElement

variable {F : Type*} [Field F] [CharP F 2] [Finite F] {τ : F ≃+* F}

theorem simple_generate (hτ : Twist τ) :
    X hτ 0 ⊔ X hτ 7 ⊔ X hτ 8 ⊔ X hτ 15 = ⊤ := by
  let J := X hτ 0 ⊔ X hτ 7 ⊔ X hτ 8 ⊔ X hτ 15
  have h (i : Fin 16) (hi : X hτ i ≤ J) : ambientX hτ i ≤ J.map (group τ).subtype := by
    rintro _ ⟨a,b,rfl⟩
    exact ⟨elem hτ i a b,hi (elem_mem hτ i a b),rfl⟩
  have hm : group τ ≤ J.map (group τ).subtype :=
    le_of_simple_roots hτ
      (h 0 (le_sup_of_le_left (le_sup_of_le_left le_sup_left)))
      (h 7 (le_sup_of_le_left (le_sup_of_le_left le_sup_right)))
      (h 8 (le_sup_of_le_left le_sup_right)) (h 15 le_sup_right)
  apply top_unique
  intro g _
  obtain ⟨x,hx,he⟩ := hm g.property
  exact (show x = g from Subtype.ext he) ▸ hx

theorem swift_derived (hτ : Twist τ) (hf : 4 ≤ Nat.card F) (a b : F) :
    swift hτ a b ∈ ⁅group τ,group τ⁆ := by
  obtain ⟨c,hc⟩ := Chevalley.Root.sq_ne hf
  have hχ : (shortChar τ c⁻¹ c : F) = c := by
    simp [shortChar,image_apply]
    field_simp
  have hn : (c : F) + 1 ≠ 0 := by
    intro h
    have he : (c : F) = 1 := add_right_cancel (h.trans (CharTwo.add_self_eq_zero (1:F)).symm)
    exact hc (by rw [he,one_pow])
  refine swift_mem_of_first hτ ?_ a b
  intro x
  let u := x / ((c : F)+1)
  have hu : (c : F)*u + u = x := by
    rw [← add_one_mul]
    exact mul_div_cancel₀ _ hn
  have hm := Subgroup.commutator_mem_commutator
    (torus_mem τ c⁻¹ c) (swift_mem hτ u 0)
  rw [commutatorElement_def,scale_short hτ,hχ,swift_inv,swift_mul,hu] at hm
  exact ⟨_,hm⟩

theorem rootElt_derived (hτ : Twist τ) (hf : 4 ≤ Nat.card F) (i : Fin 16) (a b : F) :
    rootElt hτ i a b ∈ ⁅group τ,group τ⁆ := by
  have ht : turn F ^ turns i ∈ group τ :=
    (group τ).pow_mem ((group τ).mul_mem (rho_mem τ) (sigma_mem τ)) _
  have hn := Subgroup.normalizer_commutator_ge_left (group τ) (group τ) ht
  rw [rootElt,spin]
  apply (Subgroup.mem_normalizer_iff.mp hn _).mp
  split
  · exact swift_derived hτ hf _ _
  exact long_derived τ hf _

theorem perfect (hτ : Twist τ) (hf : 4 ≤ Nat.card F) :
    ⁅group τ,group τ⁆ = group τ := by
  have h (i : Fin 16) : ambientX hτ i ≤ ⁅group τ,group τ⁆ := by
    rintro _ ⟨a,b,rfl⟩
    exact rootElt_derived hτ hf i a b
  exact le_antisymm (Subgroup.commutator_le_self _)
    (le_of_simple_roots hτ (h 0) (h 7) (h 8) (h 15))

end GI.Wilson
