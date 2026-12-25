module

public import Isomorphism.LogSquared.LeafRAM.PullCopies
public import Isomorphism.LogSquared.LeafRAM.ScalarCopies
public import Isomorphism.LogSquared.LeafRAM.Source

@[expose] public section

/-! # The sum of the simple indices for a permutation section -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 3500
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay.Root

open GI.Vector.Source GI.Simple GI.FiniteAlgebra

variable (x : Root) {H V I : Type} [Group H] [AddCommGroup V] [Module (ZMod x.p) V]
    [Fintype I] {b : ℕ}

/-- The denominator is the kernel of the additive projection from A.
Normality of this kernel follows from equivariance. Neither a splitting of
the quotient nor a splitting of an invariant submodule is required. -/
theorem section_indices (main : GI.CFSG) (π : H →* Equiv.Perm (Fin b))
    (injective : Function.Injective π) (A : Subgroup H) [hn : A.Normal]
    (f : A → V) (mul : ∀ u v, f (u*v) = f u + f v) (onto : Function.Surjective f)
    (ρ : LinearRight (ZMod x.p) H V)
    (act : ∀ (u : A) (g : H), f ⟨g⁻¹ * u.val * g,hn.conj_mem' _ u.property g⟩ = ρ.act g (f u))
    (C : Copies I ρ x.N.action) :
    (∏ i : x.chief.activeSlots, minIndex (x.chief.movingType i) ≤ b ^ sourceExponent) ∧
    ∑ i : x.chief.activeSlots, Real.logb 2 (minIndex (x.chief.movingType i)) ≤
      (sourceExponent : ℝ) * Real.logb 2 (b + 2 : ℝ) := by
  have realizes (g : H) : Realizes H ρ A f g g := by
    intro u
    exact ⟨⟨_,hn.conj_mem' _ u.property g⟩,rfl,act u g⟩
  let S : Origin H ρ := ⟨A,f,mul,onto,fun g => ⟨g,realizes g,realizes g⁻¹⟩⟩
  let _ := x.N.dimension_pos_iff.mp x.positive
  obtain ⟨T⟩ := C.origin S x.simple
  exact ⟨x.source_index main T π injective,x.source_log main T π injective⟩

end GI.LogSquared.Wide.Wire.LeafPlay.Root
end
