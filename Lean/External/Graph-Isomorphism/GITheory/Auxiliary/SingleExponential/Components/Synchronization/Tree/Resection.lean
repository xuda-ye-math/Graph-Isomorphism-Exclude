module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Tree.Bundle
public import GITheory.Auxiliary.SingleExponential.Components.Demand

@[expose] public section

/-!
# Replacing a source section without changing the comparison

The correction returned by a stabilizer-chain computation can differ
from the original correction at every label, even at the generators.
Only the coset matters. Its kernel, transfer and both sets of admissible
corrections remain unchanged.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Leaves

variable {F G I Z : Type} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)] [∀ i, Finite (C i)]
    {M : Motion F ρ C} {σ : RightAction G Z} {c : Z → I}
    (D : Leaves M σ c) (u : ∀ z, G → (C (c z))ˣ) (hu : ∀ z g, u z g ∈ D.S z g)

private theorem changeConj {A : Type} [Ring A] (u v : Aˣ) (x : A) :
    (u * v⁻¹).val * (v.val * x * (v⁻¹).val) * (v * u⁻¹).val = u.val * x * (u⁻¹).val := by
  simp only [Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]

def resection : Leaves M σ c where
  equivariance := D.equivariance
  K := D.K
  proper := D.proper
  U := u
  V := D.V
  identity z := D.ratio (D.one z) (hu z 1)
  product z g h := D.ratio (D.mul (hu z g) (hu _ h)) (hu z (g * h))
  normal z g x := by
    rw [D.normal z g x]
    have huv := D.ratio (hu z g) (D.base z g)
    have hvu := D.ratio (D.base z g) (hu z g)
    constructor
    · intro hx
      rw [← changeConj _ (D.U z g)]
      exact (D.K z).mul_mem ((D.K z).mul_mem huv hx) hvu
    · intro hx
      rw [← changeConj _ (u z g)]
      exact (D.K z).mul_mem ((D.K z).mul_mem hvu hx) huv

theorem resection_S (z : Z) (g : G) : (D.resection u hu).S z g = D.S z g := by
  ext a
  exact ⟨D.of_ratio (hu z g), fun ha => D.ratio ha (hu z g)⟩

theorem resection_T (z : Z) (g : G) : (D.resection u hu).T z g = D.T z g := by
  unfold T
  rw [resection_S]
  rfl

end GI.Auxiliary.SingleExponential.Operators.Leaves

namespace GI.Auxiliary.SingleExponential.Components.Demand

open GI.Auxiliary.Residue Ideals Aggregate

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand} (A : Demand P R x y d)

def resection (u : ∀ z, G → (Corner (A.c z))ˣ) (hu : ∀ z g, u z g ∈ A.rules.S z g) :
    Demand P R x y d where
  n := A.n
  pos := A.pos
  action := A.action
  trans := A.trans
  c := A.c
  rules := A.rules.resection u hu
  source h z := by rw [A.rules.resection_S]; exact A.source h z
  target h z := by rw [A.rules.resection_T]; exact A.target h z

end GI.Auxiliary.SingleExponential.Components.Demand
