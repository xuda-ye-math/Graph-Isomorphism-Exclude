module

public import GITheory.LogSquared.Models.CoverFacts

@[expose] public section

/-!
# The kernel bound required from the three standard orthogonal families

This statement concerns arbitrary perfect central extensions of the
projective groups. It does not assert that Omega is centrally closed.
-/

namespace GI.LogSquared.Models
open _root_.CFSG.Open

def SmallCentralKernel (T : Type) [Group T] : Prop :=
  ∀ {H : Type} [Group H] [Finite H] [Group.IsPerfect H] (q : H →* T),
    Function.Surjective q → q.ker ≤ Subgroup.center H → Nat.card q.ker ≤ 4

theorem SmallCentralKernel.change {T S : Type} [Group T] [Group S]
    (h : SmallCentralKernel T) (e : S ≃* T) : SmallCentralKernel S := by
  intro H _ _ _ q hq hc
  have he : (e.toMonoidHom.comp q).ker = q.ker := by
    ext x
    change e (q x) = 1 ↔ q x = 1
    rw [← map_one e,e.injective.eq_iff]
  rw [← he]
  exact h _ (e.surjective.comp hq) (he.symm ▸ hc)

structure PolarFacts : Prop where
  plus : ∀ {K : Type} [Field K] [Finite K] {n : ℕ}, 5 ≤ n →
    SmallCentralKernel (StatedProj (StatedOmega (StatedQuadPlus n K)))
  minus : ∀ {K : Type} [Field K] [Finite K] {n : ℕ} {b c : K}, 5 ≤ n →
    (∀ s : K, s^2 + b*s + c ≠ 0) →
    SmallCentralKernel (StatedProj (StatedOmega (StatedQuadMinus n K b c)))
  odd : ∀ {K : Type} [Field K] [Finite K] {n : ℕ}, 5 ≤ n → (2 : K) ≠ 0 →
    Odd (Nat.card K) → SmallCentralKernel (StatedProj (StatedOmega (StatedQuadOdd n K)))

end GI.LogSquared.Models
