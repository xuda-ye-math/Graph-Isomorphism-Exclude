module

public import GITheory.Group.Height.Outer.PSU.Field.Orientation

@[expose] public section

/-!
# Vanishing shift forces an ordinary unitary isometry

The full Hermitian pairing is encoded in the law of multiplication,
including its symmetric part. After the coefficient shift vanishes,
the additive action preserves that pairing exactly, so all scalar
multiplications are respected.
-/

namespace GI.Height.OuterBudget.Unitary

variable {F ι : Type*} [Field F] [StarRing F] [Fintype ι]

theorem B_separates {x y : ι → F} (h : ∀ v, B v x = B v y) : x = y := by
  classical
  funext i
  have he (z : ι → F) : B (Pi.single i 1) z = z i := by
    rw [B,Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    simp
  exact (he x).symm.trans ((h _).trans (he y))

theorem isometry_of_defect [Finite F] (A : (ι → F) →+ (ι → F)) (D : (ι → F) → F)
    (hi : Function.Injective A)
    (hd : ∀ x y, D (x+y) = D x + D y + B x y - B (A x) (A y))
    (hz : ∀ x, D x = 0) :
    ∃ a : (ι → F) ≃ₗ[F] (ι → F), (∀ x, a x = A x) ∧ ∀ x y, B (a x) (a y) = B x y := by
  have hb (x y) : B (A x) (A y) = B x y := by
    have h := hd x y
    rw [hz,hz,hz,zero_add,zero_add] at h
    exact (sub_eq_zero.mp h.symm).symm
  have hs := Finite.surjective_of_injective hi
  let a : (ι → F) →ₗ[F] (ι → F) :=
    { toAddHom := A.toAddHom
      map_smul' := by
        intro c y
        change A (c • y) = c • A y
        apply B_separates
        intro v
        obtain ⟨x,rfl⟩ := hs v
        rw [hb,B_smul,B_smul,hb] }
  exact ⟨LinearEquiv.ofBijective a ⟨hi,hs⟩,fun _ => rfl,hb⟩

end GI.Height.OuterBudget.Unitary
