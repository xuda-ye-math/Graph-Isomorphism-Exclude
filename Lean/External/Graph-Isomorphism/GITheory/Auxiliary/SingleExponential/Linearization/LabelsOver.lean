module

public import GITheory.Auxiliary.SingleExponential.Linearization.Range

@[expose] public section

/-!
# The allowed matrices are exactly the lift images

Projecting to the permutation group selects the labels. A matrix
in the same fibre differs from the specified one by a coefficient
unit. Reading that unit and lifting it over the identity proves the
reverse inclusion.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Auxiliary.SingleExponential.Linearization

open Module MulOpposite GI.Auxiliary.Radical GI.Auxiliary.Residue

variable {F W U : Type*} [Field F] [Ring W] [Algebra F W] [AddCommGroup U] [Module F U]
    {C : Subalgebra F W}

namespace Augmented

variable (A : Augmented C U)

namespace Action

variable {A} {H : Type*} [Group H] (T : A.Action H)

structure Over (G : Type*) [Group G] where
  label : H →* G
  picked : G → H
  projects : ∀ a, label (picked a) = a
  kernel : ∀ h, label h = 1 → (T.matrix h).val ∈ A.coeff.range
  onto : ∀ p : Wˣ, p.val ∈ C → ∃ h, label h = 1 ∧ T.residue h = p

namespace Over

variable {T} {G : Type*} [Group G] (D : T.Over G)

def family : Family F G A.ambient where
  coeff := A.coeff.range
  lift a := T.matrix (D.picked a)
  normal _ := T.normalizes _
  one := D.kernel _ (D.projects _)
  factor a b := by
    have e := D.kernel (D.picked a * D.picked b * (D.picked (a*b))⁻¹)
      (by rw [map_mul,map_mul,map_inv,D.projects,D.projects,D.projects,mul_inv_cancel])
    rwa [map_mul,map_mul,map_inv] at e

theorem permits (g : H) : D.family.allows (D.label g) (T.matrix g) := by
  have e := D.kernel (g * (D.picked (D.label g))⁻¹)
    (by rw [map_mul,map_inv,D.projects,mul_inv_cancel])
  rw [map_mul,map_inv] at e
  exact e

variable [Finite A.ambient]

theorem lift_unit (p : A.ambientˣ) (hp : p.val ∈ A.coeff.range) :
    ∃ g, D.label g = 1 ∧ T.matrix g = p := by
  obtain ⟨g,hg,he⟩ := D.onto _ (A.readUnit_mem p hp)
  refine ⟨g,hg,Units.ext (A.read_injective (D.kernel g hg) hp ?_)⟩
  rw [T.read,he,A.readUnit_val]

theorem realizes {a : G} {p : A.ambientˣ} (h : D.family.allows a p) :
    ∃ g, D.label g = a ∧ T.matrix g = p := by
  obtain ⟨g,hg,he⟩ := D.lift_unit (p * (T.matrix (D.picked a))⁻¹) h
  exact ⟨g*D.picked a,by rw [map_mul,hg,D.projects,one_mul],
    by rw [map_mul,he,inv_mul_cancel_right]⟩

theorem invariant : GI.Auxiliary.SingleExponential.Components.Invariant D.family D.family
    A.embed.range := by
  apply GI.Auxiliary.SingleExponential.Components.Invariant.of_base
  · rintro _ ⟨x,rfl⟩ _ ⟨c,rfl⟩
    exact ⟨A.post c x,(A.embed_right c x).symm⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨c,rfl⟩
    exact ⟨A.left c x,(A.embed_left c x).symm⟩
  · rintro a _ ⟨x,rfl⟩
    refine ⟨T.move (D.picked a) x,?_⟩
    change _ = ((T.matrix (D.picked a))⁻¹).val * A.embed x * (T.matrix (D.picked a)).val
    rw [mul_assoc,T.transport,Units.inv_mul_cancel_left]

end Over
end Action

end Augmented
end GI.Auxiliary.SingleExponential.Linearization
