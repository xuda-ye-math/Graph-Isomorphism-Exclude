module

public import GIReduce.Auxiliary.SingleExponential.Operators.Space

@[expose] public section

/-!
# Escape from a second algebra in the same ambient space

Pull the second algebra back through the displayed embedding of the
first. Its dimension can only decrease. No automorphism of the ambient
algebra or of the second algebra is needed.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Escape

open GI.FiniteAlgebra Module Equiv

variable {F A W : Type} [Field F] [Ring A] [Algebra F A] [Ring W] [Algebra F W]
    (f : A →ₐ[F] W) (J : Subalgebra F W)

theorem proper (hp : ¬ f.range ≤ J) : J.comap f ≠ ⊤ := by
  intro h
  apply hp
  rintro _ ⟨x,rfl⟩
  exact show x ∈ J.comap f from h.symm ▸ (show x ∈ (⊤ : Subalgebra F A) by simp)

theorem pull_rank [Finite W] (hf : Function.Injective f) :
    finrank F (J.comap f) ≤ finrank F J := by
  let u := (f.toLinearMap.comp (J.comap f).val.toLinearMap).codRestrict
    J.toSubmodule (fun x => x.property)
  exact LinearMap.finrank_le_finrank_of_injective
    (f := u) (fun x y e => Subtype.ext (hf (congrArg Subtype.val e)))

variable {X G : Type} [Fintype X] [DecidableEq X] [Group G]
    (d : Tables.Subset.Domain X) (π : G →* Perm X) (hinj : Function.Injective π)
    {p n : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] [Algebra (ZMod p) A]
    [IsScalarTower (ZMod p) F A] (b : Basis (Fin n) (ZMod p) A)
    (ρ : G →* A ≃ₐ[F] A) [Finite A] [IsSemisimpleRing A] [Fintype (Label A)]
    (hp : ¬ f.range ≤ J)

def external := selected d π hinj b ρ (J.comap f) (proper f J hp)

theorem outside : f (external f J d π hinj b ρ hp) ∉ J :=
  (selected_good d π hinj b ρ (J.comap f) (proper f J hp)).1

theorem small [Finite W] (hf : Function.Injective f) :
    finrank F (test ρ (external f J d π hinj b ρ hp)) ≤
      bound (Fintype.card X) (finrank F J) + 1 := by
  have h := (selected_good d π hinj b ρ (J.comap f) (proper f J hp)).2
  exact (test_rank _ _).trans (Nat.add_le_add_right
    (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (pull_rank f J hf) _))) _)

end GI.Auxiliary.SingleExponential.Operators.Escape
