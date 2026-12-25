module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil.Covariance

@[expose] public section

/-!
# Changes of representative in an ambient group
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil

open GI.Auxiliary.SingleExponential.Operators GI.Position.Batches
open GI.Auxiliary.Projection GI.Auxiliary.Common Module MulOpposite


variable {G : Type} [Group G] {N : Subgroup G}
    {K C V : Type} [Field K] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V] {B : Coefficients K N C} {P : Anchor B V}

/-- Covariance under coordinate changes inducing conjugation by an element
of the ambient group on the labels of the comparison. -/
def Natural (Q : Question P) : Prop :=
  ∀ (f : V →+ V) (a : C → C), Intertwines P f a →
    ∀ (k : G) (τ : N →* N), (∀ g, (τ g).val = k * g.val * k⁻¹) →
    (∀ g x, f (P.ρ.act g x) = P.ρ.act (τ g) (f x)) → Preserves Q f a

theorem precise_natural (P : Anchor B V) : Natural P.exactTest :=
  fun _ _ h _ _ _ _ => h.precise

theorem projected_natural [Finite C] (P : Anchor B V) {L : Subgroup N} [L.Normal]
    (d : L ≤ B.σ.ker) (rev : Bool)
    (keep : ∀ (k : G) (τ : N →* N), (∀ g, (τ g).val = k * g.val * k⁻¹) →
      ∀ g ∈ L, τ g ∈ L) :
    Natural (P.projected d rev) := by
  intro f a h k τ e move
  exact h.projected
    (fun g => ⟨⟨τ g, keep k τ e g g.property⟩,move g⟩) d rev

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Pencil
