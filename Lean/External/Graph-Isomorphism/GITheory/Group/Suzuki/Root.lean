module

public import GITheory.Group.Suzuki.Matrix

@[expose] public section

/-!
# The Suzuki root survives with all square scalars

For the twisting automorphism `π` the identity `π²(x) = x²` gives an
explicit torus parameter for each desired square. No simplicity or
order formula for the generated group is needed.
-/

namespace GI.Suzuki

open Matrix
variable {F : Type*} [Field F] {π : F ≃+* F}

def parameter (π : F ≃+* F) (c : Fˣ) : Fˣ :=
  Units.mk0 (c.val^2 / π c.val) (by simp)

theorem scale (hπ : ∀ x, π (π x) = x^2) (c : Fˣ) (a : F) :
    root π a * diagonal π (parameter π c) =
      diagonal π (parameter π c) * root π (c.val^2 * a) := by
  have he : (parameter π c).val * π (parameter π c).val = π c.val := by
    change c.val^2 / π c.val * π (c.val^2 / π c.val) = _
    rw [map_div₀,map_pow,hπ]
    field_simp
  apply Subtype.ext
  apply Units.ext
  change S π 0 a * D π (parameter π c) = D π (parameter π c) * S π 0 (c.val^2*a)
  unfold D
  rw [he]
  ext i j
  rw [mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [S,parameter] <;> field_simp

theorem power (hπ : ∀ x, π (π x) = x^2) : PowerScalars (group π) F 2 := by
  refine ⟨root π,root_injective π,root_add π,fun c =>
    ⟨(diagonal π (parameter π c))⁻¹,fun a => ?_⟩⟩
  rw [inv_mul_eq_iff_eq_mul,← mul_assoc,← scale hπ,mul_inv_cancel_right]

theorem order [Finite F] (π : F ≃+* F) : Nat.card (group π) ≤ Nat.card F ^ 16 := by
  have hi : Function.Injective (fun g : group π => g.val.val) :=
    Units.val_injective.comp Subtype.val_injective
  have h := Nat.card_le_card_of_injective _ hi
  rw [Matrix.card_matrix,Nat.card_fin] at h
  exact h

end GI.Suzuki

namespace GI.Simple

universe u v
variable {T : Type u} [Group T] {d : ℕ}

/-- The standard Suzuki group with its twisting automorphism. -/
def SuzukiFamily (T : Type u) [Group T] : Prop :=
  ∃ (F : Type v) (_ : Field F) (_ : Finite F) (π : F ≃+* F),
    (∀ x, π (π x) = x^2) ∧ Nonempty (Suzuki.group π ≃* T)

theorem SuzukiFamily.bounded (h : SuzukiFamily.{u,v} T) : BoundedRoot.{u,v} T 16 := by
  obtain ⟨F,_,_,π,hπ,⟨e⟩⟩ := h
  exact .of_field ((Suzuki.power hπ).map e.toMonoidHom e.injective)
    ((Nat.card_congr e.toEquiv).symm.le.trans (Suzuki.order π))

theorem SuzukiFamily.order [Finite T] [Nontrivial T] (h : SuzukiFamily.{u,v} T)
    (hd : EmbedsSym d T) : Nat.card T ≤ d^32 :=
  h.bounded.order hd

end GI.Simple
