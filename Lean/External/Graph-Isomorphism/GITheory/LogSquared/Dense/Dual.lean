module

public import GITheory.LogSquared.Dense.Loss
public import GITheory.Algebra.Finite.Fields

@[expose] public section

/-!
# Counting additive annihilators over the prime field
-/

set_option autoImplicit false
namespace GI.LogSquared.Dense
open Module
variable {F : Type} [Field F] {a b k n r t : ℕ}

theorem linear_size (K V : Type) [Field K] [Finite K] [AddCommGroup V]
    [Module K V] [Finite V] : Nat.card V = Nat.card K ^ finrank K V := by
  let _ : Module.Finite K V := Module.Finite.of_finite
  have h := Nat.card_congr (Module.finBasis K V).equivFun.toEquiv
  rwa [Nat.card_fun,Nat.card_fin] at h

theorem dual_size {V : Type} [Finite F] [AddCommGroup V] [Module F V] [Finite V]
    (A : Submodule F V) : Nat.card A * Nat.card A.dualAnnihilator = Nat.card V := by
  let _ : Module.Finite F V := Module.Finite.of_finite
  let _ : Finite (Dual F V) := Module.finite_of_finite F
  rw [linear_size F A,linear_size F A.dualAnnihilator,← pow_add,
    Subspace.finrank_add_finrank_dualAnnihilator_eq,← linear_size F V]

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]

def probe (l : F →ₗ[ZMod p] ZMod p) (w : Vec F b) : Dual (ZMod p) (Vec F b) :=
  l.comp (AddMonoidHom.toZModLinearMap p
    (show Vec F b →+ F from ⟨⟨fun u => u ⬝ᵥ w,zero_dotProduct _⟩,
      fun u v => add_dotProduct u v w⟩))

theorem separates (l : F →ₗ[ZMod p] ZMod p) (hl : l ≠ 0) :
    Function.Injective (probe (b := b) l) := by
  intro u v he
  funext i
  by_contra hn
  apply hl
  ext a
  let c := a / (u i - v i)
  have h : l (Pi.single i c ⬝ᵥ u) = l (Pi.single i c ⬝ᵥ v) :=
    congrArg (fun g : Dual (ZMod p) (Vec F b) => g (Pi.single i c)) he
  rw [single_dotProduct,single_dotProduct,← sub_eq_zero,← map_sub,← mul_sub,
    div_mul_cancel₀ _ (sub_ne_zero.mpr hn)] at h
  exact h

end GI.LogSquared.Dense
