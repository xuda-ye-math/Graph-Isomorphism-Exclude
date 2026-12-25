module

public import GIReduce.LogSquared.Coordinates.TensorIndex

@[expose] public section

/-! # Compare nonzero covectors by all pairs of basis columns -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra Module Submodule
namespace TensorIndex

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]
    {n : ℕ} (b : Basis (Fin n) E V) (x y : Dual E V)

theorem sameLine (hx : x ≠ 0) (hy : y ≠ 0) :
    (∀ i j, x (b i) * y (b j) = x (b j) * y (b i)) ↔ E ∙ x = E ∙ y := by
  constructor
  · intro h
    have hn : ∃ i, x (b i) ≠ 0 := by
      by_contra! hz
      exact hx (b.ext fun i => (hz i).trans (LinearMap.zero_apply _).symm)
    obtain ⟨i,hi⟩ := hn
    have e : (y (b i) / x (b i)) • x = y := by
      apply b.ext
      intro j
      rw [LinearMap.smul_apply,smul_eq_mul,div_mul_eq_mul_div,div_eq_iff hi,
        mul_comm (y (b i)),← h i j,mul_comm]
    have hne : y (b i) / x (b i) ≠ 0 := fun hz => hy (e.symm.trans (by rw [hz,zero_smul]))
    exact span_singleton_eq_span_singleton.mpr ⟨Units.mk0 _ hne,e⟩
  · intro h
    obtain ⟨u,hu⟩ := span_singleton_eq_span_singleton.mp h
    rw [← hu]
    intro i j
    simp only [Units.smul_def,LinearMap.smul_apply,smul_eq_mul]
    ring

end TensorIndex
end GI.LogSquared.Coordinates.Native
end
