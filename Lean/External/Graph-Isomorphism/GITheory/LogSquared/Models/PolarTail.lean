module

public import GITheory.LogSquared.Models.PolarTransport

@[expose] public section

/-!
# Normalize a residual form by scaling one side of every hyperbolic pair
-/

namespace GI.LogSquared.Models
open Matrix Module GI.Simple.ClassicalBridge _root_.CFSG.Open
open scoped MatrixGroups
variable {F V : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V]
    {Q : QuadraticForm F V}
open GI.ClassicalGroup
variable {Z : Type} [AddCommGroup Z] [Module F Z] [Finite Z] {n : ℕ}


variable {J : Type}

noncomputable def joinTail (n : ℕ) (u : (J → F) ≃ₗ[F] Z) (c : Fˣ) :
    (Fin n ⊕ Fin n ⊕ J → F) ≃ₗ[F] Space (Fin n) F Z :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ F F).trans
    ((LinearEquiv.smulOfUnit c).prodCongr
      ((LinearEquiv.sumArrowLequivProdArrow _ _ F F).trans
        ((LinearEquiv.refl F _).prodCongr u)))

omit [Finite F] [Finite Z] in
theorem joinTail_value (u : (J → F) ≃ₗ[F] Z) (c : Fˣ)
    (R : QuadraticForm F Z) (x : Fin n ⊕ Fin n ⊕ J → F) :
    ClassicalGroup.quadratic R (joinTail n u c x) =
      c.val * (∑ i, x (.inl i) * x (.inr (.inl i))) +
      R (u fun j => x (.inr (.inr j))) := by
  change (c.val • (fun i => x (.inl i))) ⬝ᵥ (fun i => x (.inr (.inl i))) + _ = _
  rw [smul_dotProduct,smul_eq_mul]
  rfl

omit [Finite F] in
theorem tail_coordinates {J : Type} [Fintype J] (hd : finrank F Z = Fintype.card J) :
    Nonempty ((J → F) ≃ₗ[F] Z) := by
  let _ := Module.Finite.of_finite (R := F) (M := Z)
  exact ⟨LinearEquiv.ofFinrankEq _ _ (by rw [finrank_pi,hd])⟩

end GI.LogSquared.Models
