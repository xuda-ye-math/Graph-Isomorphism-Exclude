module

public import GITheory.LogSquared.Classical.Realize

@[expose] public section

/-!
# A full action supplies the complement action

Compatibility of the phase forces injectivity of the inclusion.
Consequently the multiplication law and invariance of the small
multiplier can both be obtained from the larger action.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module

variable {K G L : Type*} {U B Z C : Type} [Field K] [Group G] [Group L]
    [AddCommGroup U] [AddCommGroup B] [AddCommGroup Z] [AddCommGroup C]
    (D : Data U Z K) (E : Data B C K) (i : U →+ B) (π : L → (U ≃+ U))
    (δ : G → (B ≃+ B)) (μ : L →* G)

theorem inject_parameter (h : ∀ u v, E.phase (i u) (i v) = D.phase u v) :
    Function.Injective i := by
  intro x y e
  apply D.distinct
  funext u
  apply mul_right_cancel₀ (show D.phase x u ≠ 0 from Units.ne_zero _)
  have h₁ : D.phase x u = D.phase y u := by rw [← h,← h,e]
  have h₂ : D.phase u x = D.phase u y := by rw [← h,← h,e]
  rw [D.weight_mul,h₂,h₁,D.weight_mul]

theorem restriction_preserves (hp : E.Preserves δ)
    (h : ∀ l, Summand D E i (π l) (δ (μ l))) : D.Preserves π := by
  constructor
  · intro g k z
    apply inject_parameter D E i (h 1).phase
    rw [← (h (g*k)).agree,map_mul,hp.mul,(h k).agree,(h g).agree]
  intro g u v
  rw [← (h g).phase,← (h g).agree,← (h g).agree,hp.phase,(h g).phase]

end GI.LogSquared.Classical.Twist.Data
