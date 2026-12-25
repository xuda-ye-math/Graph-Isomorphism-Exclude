module

public import GITheory.Vector.Homogeneous.Quartic.Residual.Count
public import GITheory.Vector.Homogeneous.Quartic.Index.Residual

@[expose] public section

/-!
# Order of a residual quotient on a homogeneous restriction

The simple-coordinate decomposition is chosen only inside the proof.
An external budget may use any common upper bound on the logarithmic
dimension.
-/

namespace GI.Quartic

open GI.RadicalFree Subgroup

variable {G : Type} [Group G] [Finite G] (K : Subgroup G) (C : Subgroup K)
    [(C.map K.subtype).Normal] {Q : Type} [Group Q] [Finite Q] (p : C →* Q)
    (ho : Function.Surjective p) (hz : p.ker ≤ center C) (hr : RadicalFree Q)
    {F U : Type} [Field F] [AddCommGroup U] [Module F U] [Finite U]
    (σ : K →* (U ≃ₗ[F] U))
    (hsub : ∀ D : Subgroup K, (D.map K.subtype).Normal →
      ∀ W : Submodule F U, W ≠ ⊥ → (∀ g ∈ D, ∀ x ∈ W, σ g x ∈ W) →
        ∀ g ∈ D, (∀ x ∈ W, σ g x = x) → g = 1)
    (hf : Function.Injective σ) {d : ℕ} (hg : GammaHat d Q)

include ho hz hr hsub hf hg

theorem residual_bound_of_le {r : ℕ} (ht : Nat.clog 2 (Module.finrank F U + 1) ≤ r) :
    Nat.card Q ≤ 2^((9409*d^2+r)*r) := by
  let _ := Fintype.ofFinite (minima Q)
  obtain ⟨P⟩ := hr.powers
  exact residual_order hr P hg ((residual_count K C p ho hz hr P σ hsub hf).trans ht)

theorem residual_bound :
    let r := Nat.clog 2 (Module.finrank F U + 1)
    Nat.card Q ≤ 2^((9409*d^2+r)*r) :=
  residual_bound_of_le K C p ho hz hr σ hsub hf hg le_rfl

end GI.Quartic
