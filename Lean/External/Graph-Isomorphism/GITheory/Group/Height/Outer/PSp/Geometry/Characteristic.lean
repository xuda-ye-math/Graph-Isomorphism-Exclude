module

public import GITheory.Group.Height.Outer.PSp.Lines.Center

@[expose] public section

/-!
# Canonical lifts of elements killed by the characteristic

A central symplectic scalar is fixed by the Frobenius map, including
in characteristic two. If x is any lift of an element of order dividing
p, then x times the inverse of its p-th power is the unique such lift
whose own p-th power is trivial.
-/

namespace GI.Height.OuterBudget.Symp

open GI.Symplectic

variable {F E T : Type*} [Field F] [Field E] [Algebra F E] [Group T] {ℓ : E →ₗ[F] F}

theorem scaled_pow (v : E × E) (c : F) (n : ℕ) :
    scaled ℓ v c ^ n = scaled ℓ v (n * c) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,scaled_add]

theorem scaled_char (v : E × E) (c : F) : scaled ℓ v c ^ ringChar F = 1 := by
  rw [scaled_pow,CharP.cast_eq_zero F (ringChar F),zero_mul,scaled_zero]

variable [Finite F]

theorem center_char (hℓ : ℓ 1 = 1) {x : Sp ℓ} (hx : x ∈ Subgroup.center (Sp ℓ)) :
    x ^ ringChar F = x := by
  obtain ⟨c,hc,he⟩ := scalar_center hℓ x hx
  let _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  have hf : c ^ ringChar F = c := by
    rw [← frobenius_def]
    rcases sq_eq_one_iff.mp hc with rfl|rfl
    · exact map_one _
    rw [map_neg,map_one]
  have hp (v : E × E) (n : ℕ) : (x^n).val v = (c^n) • v := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_smul]; rfl
    | succ n ih => rw [pow_succ',Symplectic.mul_apply,ih,he,smul_smul,pow_succ']
  apply Symplectic.ext
  intro v
  rw [hp,hf,he]

variable (hℓ : ℓ 1 = 1) (p : Sp ℓ →* T)
    (hk : p.ker ≤ Subgroup.center (Sp ℓ))
include hℓ hk

theorem exists_char_lift (hp : Function.Surjective p) {a : T} (ha : a ^ ringChar F = 1) :
    ∃ g : Sp ℓ, p g = a ∧ g ^ ringChar F = 1 := by
  obtain ⟨x,rfl⟩ := hp a
  have hx : p (x ^ ringChar F) = 1 := by rwa [map_pow]
  refine ⟨x * (x ^ ringChar F)⁻¹,by rw [map_mul,map_inv,hx,inv_one,mul_one],?_⟩
  rw [(Commute.self_pow _ _).inv_right.mul_pow,inv_pow,
    center_char hℓ (hk (MonoidHom.mem_ker.mpr hx)),mul_inv_cancel]

theorem char_lift_eq {x y : Sp ℓ} (hx : x ^ ringChar F = 1) (hy : y ^ ringChar F = 1)
    (he : p x = p y) : x = y := by
  let z := x⁻¹ * y
  have hz : z ∈ Subgroup.center (Sp ℓ) :=
    hk (MonoidHom.mem_ker.mpr (by rw [show z = x⁻¹ * y from rfl,map_mul,map_inv,he,inv_mul_cancel]))
  have hc : Commute x z := Subgroup.mem_center_iff.mp hz _
  have hz' : x * z = y := mul_inv_cancel_left _ _
  rw [← hz',hc.mul_pow,hx,one_mul,center_char hℓ hz] at hy
  rwa [hy,mul_one] at hz'

end GI.Height.OuterBudget.Symp
