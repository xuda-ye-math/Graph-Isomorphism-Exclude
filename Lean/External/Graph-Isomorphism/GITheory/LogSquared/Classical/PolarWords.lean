module

public import GITheory.LogSquared.Classical.ExactLift

@[expose] public section

/-!
# Two explicit commutators for each linear operator
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

open GI.FiniteAlgebra Natural Module
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (ρ : ProjectiveRight K G M) (B : Heads Q G) (P : Plane Q) (C : Chart P)

def word (v : W) : M ≃ₗ[K] M :=
  ⁅ρ.act B.g⁻¹,ρ.act (B.X v)⁻¹⁆ * ⁅ρ.act (B.X P.u)⁻¹,ρ.act (B.Y ((-Q v) • P.v))⁻¹⁆

theorem word_eq (v : W) :
    word ρ B P v = linearPart ρ (MonoidHom.id G)
      (B.corrected (extension ρ (MonoidHom.id G)) P v) := rfl

def operators (C : Chart P) : Multiplicative W →* (M ≃ₗ[K] M) where
  toFun v := word ρ B P (toAdd v)
  map_one' := by
    let D := extension ρ (MonoidHom.id G)
    have he := B.corrected_add D C 0 0
    rw [zero_add] at he
    have h : B.corrected D P 0 = 1 := (mul_left_cancel ((mul_one _).trans he)).symm
    change word ρ B P 0 = _
    rw [word_eq,h,map_one]
  map_mul' v w := by
    change word ρ B P (toAdd v + toAdd w) = _
    rw [word_eq,B.corrected_add _ C,map_mul]
    rfl

theorem operators_over (v : W) :
    Align ρ (MonoidHom.id G) (B.Y v) (operators ρ B P C (ofAdd v)) := by
  let D := extension ρ (MonoidHom.id G)
  have he : (B.corrected D P v).val.1 = B.Y v := B.over D P v
  rw [← he]
  exact (B.corrected D P v).property

theorem operators_conj (h : omegaGroup Q) (v : W) :
    MulAut.conj (ρ.act (B.H h)⁻¹) (operators ρ B P C (ofAdd v)) =
      operators ρ B P C (ofAdd (h.val v)) := by
  let D := extension ρ (MonoidHom.id G)
  have e := congrArg (linearPart ρ (MonoidHom.id G))
    (B.equivariant D P h (D.lift (B.H h)) (D.over _) v)
  rw [MulAut.conj_apply,map_mul,map_mul,map_inv] at e
  exact e

end GI.LogSquared.Classical.Polar
