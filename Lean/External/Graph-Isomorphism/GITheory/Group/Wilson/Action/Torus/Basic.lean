module

public import GITheory.Group.Wilson.Action.Roots

@[expose] public section

/-!
# The split torus of the large Ree group

The two diagonal entries at the first unprimed and doubly primed
coordinates recover both parameters. This identifies the subgroup
with the direct product of two copies of the unit group.
-/

namespace GI.Wilson

open Point

variable {F : Type*} [Field F] (τ : F ≃+* F)

theorem image_one : image τ 1 = 1 := map_one (Units.map τ.toRingHom.toMonoidHom)

theorem image_mul (a b : Fˣ) : image τ (a*b) = image τ a * image τ b :=
  map_mul (Units.map τ.toRingHom.toMonoidHom) a b

theorem image_inv (a : Fˣ) : image τ a⁻¹ = (image τ a)⁻¹ :=
  map_inv (Units.map τ.toRingHom.toMonoidHom) a

theorem image_div (a b : Fˣ) : image τ (a/b) = image τ a / image τ b :=
  map_div (Units.map τ.toRingHom.toMonoidHom) a b

theorem image_pow (a : Fˣ) (n : ℕ) : image τ (a^n) = (image τ a)^n :=
  map_pow (Units.map τ.toRingHom.toMonoidHom) a n

theorem image_image {τ : F ≃+* F} (hτ : Twist τ) (a : Fˣ) :
    image τ (image τ a) = a^2 := by
  apply Units.ext
  rw [image_apply,image_apply,hτ,Units.val_pow_eq_pow_val]

theorem weight_mul (a b c d : Fˣ) (i : Point) :
    weight τ (a*c) (b*d) i = weight τ a b i * weight τ c d i := by
  cases i <;> simp [weight,image_mul,mul_pow,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]

theorem torus_mul (a b c d : Fˣ) :
    torus τ a b * torus τ c d = torus τ (a*c) (b*d) := by
  apply LinearEquiv.ext
  intro x
  funext i
  simp only [mul_apply_eq_comp,torus_apply,weight_mul,Units.val_mul,mul_assoc]

theorem torus_one : torus τ 1 1 = 1 := by
  apply LinearEquiv.ext
  intro x
  change torus τ 1 1 x = x
  funext i
  cases i <;> simp [torus_apply,weight,image_one]

theorem torus_inv (a b : Fˣ) : (torus τ a b)⁻¹ = torus τ a⁻¹ b⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [torus_mul,mul_inv_cancel,mul_inv_cancel,torus_one]

theorem torus_injective {a b c d : Fˣ} (he : torus τ a b = torus τ c d) :
    a = c ∧ b = d := by
  have ht (i : Point) := congrArg (fun f : Ambient F => f (fun _ => 1) i) he
  constructor
  · apply Units.ext
    simpa [torus_apply,weight] using ht m4
  apply Units.ext
  simpa [torus_apply,weight] using ht bm4

variable [CharP F 2]

def torusHom : Fˣ × Fˣ →* group τ where
  toFun t := ⟨torus τ t.1 t.2,torus_mem τ _ _⟩
  map_one' := Subtype.ext (torus_one τ)
  map_mul' s t := Subtype.ext (torus_mul τ s.1 s.2 t.1 t.2).symm

theorem torusHom_injective : Function.Injective (torusHom τ) := by
  intro s t h
  have he := torus_injective τ (a := s.1) (b := s.2) (c := t.1) (d := t.2)
    (congrArg Subtype.val h)
  exact Prod.ext he.1 he.2

def H : Subgroup (group τ) := (torusHom τ).range

theorem mem_H (g : group τ) : g ∈ H τ ↔ ∃ a b, torus τ a b = g.val := by
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    exact ⟨a,b,rfl⟩
  rintro ⟨a,b,h⟩
  exact ⟨(a,b),Subtype.ext h⟩

theorem torus_mem_H (a b : Fˣ) : (⟨torus τ a b,torus_mem τ a b⟩ : group τ) ∈ H τ :=
  (mem_H τ _).mpr ⟨a,b,rfl⟩

noncomputable def torusEquiv : Fˣ × Fˣ ≃* H τ :=
  MonoidHom.ofInjective (f := torusHom τ) (torusHom_injective τ)

theorem torusEquiv_apply (a b : Fˣ) :
    (torusEquiv τ (a,b)).val.val = torus τ a b := rfl

theorem H_abelian : IsMulCommutative (H τ) := by
  apply isMulCommutative_iff.mpr
  intro g h
  obtain ⟨s,rfl⟩ := (torusEquiv τ).surjective g
  obtain ⟨t,rfl⟩ := (torusEquiv τ).surjective h
  rw [← map_mul,← map_mul,mul_comm s t]

theorem H_card [Finite F] : Nat.card (H τ) = (Nat.card F - 1)^2 := by
  rw [← Nat.card_congr (torusEquiv τ).toEquiv,Nat.card_prod,Nat.card_units,pow_two]

end GI.Wilson
