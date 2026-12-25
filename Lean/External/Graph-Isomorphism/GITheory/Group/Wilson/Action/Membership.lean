module

public import GITheory.Group.Wilson.Action.Torus.Scale

@[expose] public section

/-!
# Root elements belong to the concrete generated group

Torus conjugation of the short generator gives a full system of
representatives of the first layer. Their squares give the second
layer because `a ↦ a τ(a)` is bijective.
-/

namespace GI.Wilson

variable {F : Type*} [Field F] [CharP F 2] {τ : F ≃+* F}

omit [CharP F 2] in
theorem twist_product_surjective (hτ : Twist τ) (b : F) : ∃ a, a * τ a = b := by
  by_cases hb : b = 0
  · exact ⟨0,by simp [hb]⟩
  refine ⟨τ b / b,?_⟩
  rw [map_div₀,hτ b]
  field_simp
  simp [hb]

theorem swift_unit_mem (hτ : Twist τ) (a : F) : swift hτ a (a*τ a) ∈ group τ := by
  by_cases ha : a = 0
  · rw [ha,zero_mul,swift_zero]
    exact (group τ).one_mem
  let c := Units.mk0 a ha
  let u := (c * image τ c)⁻¹
  have hu : shortChar τ u 1 = c := by
    simp only [shortChar,u,image_inv,image_mul,image_image hτ,image_one,one_pow,div_one,mul_one]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,pow_two]
    simp [mul_comm,mul_left_comm,mul_assoc]
  have hh := scale_short hτ u 1 1 1
  rw [hu,mul_one,mul_one,swift_one] at hh
  change swift hτ c.val (c.val * τ c.val) ∈ group τ
  rw [← hh]
  exact (group τ).mul_mem ((group τ).mul_mem (torus_mem τ _ _) (short_mem _))
    ((group τ).inv_mem (torus_mem τ _ _))

theorem swift_center_mem (hτ : Twist τ) (b : F) : swift hτ 0 b ∈ group τ := by
  obtain ⟨a,rfl⟩ := twist_product_surjective hτ b
  have hm := (group τ).mul_mem (swift_unit_mem hτ a) (swift_unit_mem hτ a)
  rwa [swift_mul,CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,zero_add] at hm

theorem swift_mem (hτ : Twist τ) (a b : F) : swift hτ a b ∈ group τ := by
  have hm := (group τ).mul_mem (swift_center_mem hτ (b+a*τ a)) (swift_unit_mem hτ a)
  rwa [swift_mul,zero_add,zero_mul,add_zero,add_assoc,CharTwo.add_self_eq_zero,add_zero] at hm

theorem spin_mem (τ : F ≃+* F) (k : ℕ) {g : Ambient F} (hg : g ∈ group τ) :
    spin F k g ∈ group τ := by
  have hn := (group τ).pow_mem ((group τ).mul_mem (rho_mem τ) (sigma_mem τ)) k
  exact (group τ).mul_mem ((group τ).mul_mem hn hg) ((group τ).inv_mem hn)

variable [Finite F]

theorem rootElt_mem (hτ : Twist τ) (i : Fin 16) (a b : F) : rootElt hτ i a b ∈ group τ := by
  apply spin_mem
  split
  · exact swift_mem hτ _ _
  exact long_mem τ _

def elem (hτ : Twist τ) (i : Fin 16) (a b : F) : group τ :=
  ⟨rootElt hτ i a b,rootElt_mem hτ i a b⟩

theorem elem_val (hτ : Twist τ) (i : Fin 16) (a b : F) :
    (elem hτ i a b).val = rootElt hτ i a b := rfl

theorem elem_mem (hτ : Twist τ) (i : Fin 16) (a b : F) : elem hτ i a b ∈ X hτ i :=
  (mem_X hτ i _).mpr ⟨a,b,rfl⟩

theorem mem_X_elem (hτ : Twist τ) (i : Fin 16) (g : group τ) :
    g ∈ X hτ i ↔ ∃ a b, elem hτ i a b = g := by
  rw [mem_X]
  exact ⟨fun ⟨a,b,h⟩ => ⟨a,b,Subtype.ext h⟩,fun ⟨a,b,h⟩ => ⟨a,b,congrArg Subtype.val h⟩⟩

theorem elem_mul (hτ : Twist τ) (i : Fin 16) (a b c d : F) :
    elem hτ i a b * elem hτ i c d = elem hτ i (a+c) (b+d+a*τ c) :=
  Subtype.ext (rootElt_mul hτ i a b c d)

theorem elem_first (hτ : Twist τ) (i : Fin 16) (a b c d : F)
    (h : elem hτ i a b = elem hτ i c d) : a = c := by
  have he := congrArg Subtype.val h
  rw [elem_val,elem_val,rootElt,rootElt,spin,spin,mul_left_inj,mul_right_inj] at he
  split at he
  · exact (swift_injective hτ he).1
  by_contra hn
  apply long_ne τ (a+c) (fun e => hn (by
    simpa [add_assoc,CharTwo.add_self_eq_zero] using congrArg (· + c) e))
  rw [long_add,he,← long_add,CharTwo.add_self_eq_zero,long_zero]

end GI.Wilson
