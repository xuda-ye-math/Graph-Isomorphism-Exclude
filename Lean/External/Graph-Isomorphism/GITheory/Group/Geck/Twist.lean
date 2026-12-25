module

public import GITheory.Group.Geck.Symmetry

@[expose] public section

/-!
# The actual twisted automorphism on the generated group

Existence is by induction on words in generators. Uniqueness follows
from bijectivity of the semilinear change of coordinates.
-/

noncomputable section
namespace GI.Geck

open RootPairing
variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base}

namespace Diagram
variable (D : Diagram b) {E : Type*} [Field E] (τ : E ≃+* E)
  [Fintype ι] [P.IsReduced]

theorem intertwines (g : group b E) :
    ∃ h : group b E, ∀ x, D.action τ (g.val x) = h.val (D.action τ x) := by
  obtain ⟨g,hg⟩ := g
  change ∃ h : group b E, ∀ x, D.action τ (g x) = h.val (D.action τ x)
  induction hg using Subgroup.closure_induction with
  | mem f hf =>
    obtain ⟨i,a,rfl|rfl⟩ := hf
    · exact ⟨⟨_,positive_mem (D.base i) (τ a)⟩,D.action_positive τ i a⟩
    · exact ⟨⟨_,negative_mem (D.base i) (τ a)⟩,D.action_negative τ i a⟩
  | one => exact ⟨1,fun _ => rfl⟩
  | mul g h _ _ ig ih =>
    obtain ⟨g',hg'⟩ := ig
    obtain ⟨h',hh'⟩ := ih
    refine ⟨g'*h',fun x => ?_⟩
    rw [mul_apply_eq_comp,hg',hh']
    rfl
  | inv g _ ig =>
    obtain ⟨g',hg'⟩ := ig
    refine ⟨g'⁻¹,fun x => ?_⟩
    apply g'.val.injective
    rw [← hg']
    exact (congrArg (D.action τ) (g.apply_symm_apply x)).trans (g'.val.apply_symm_apply _).symm

def twistHom : group b E →* group b E :=
  MonoidHom.mk' (fun g => (D.intertwines τ g).choose) (by
    intro g h
    apply Subtype.ext
    apply LinearEquiv.ext
    intro y
    obtain ⟨x,rfl⟩ := (D.action τ).surjective y
    rw [← (D.intertwines τ (g*h)).choose_spec]
    change D.action τ (g.val (h.val x)) =
      (D.intertwines τ g).choose.val ((D.intertwines τ h).choose.val (D.action τ x))
    rw [← (D.intertwines τ h).choose_spec,← (D.intertwines τ g).choose_spec])

theorem twist_spec (g : group b E) (x : Index b → E) :
    D.action τ (g.val x) = (D.twistHom τ g).val (D.action τ x) :=
  (D.intertwines τ g).choose_spec x

theorem twist_injective : Function.Injective (D.twistHom τ) := by
  intro g h he
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  apply (D.action τ).injective
  rw [twist_spec,twist_spec,he]

variable [Finite E]

def twist : group b E ≃* group b E :=
  let _ : Finite (group b E) := Finite.of_injective (fun g : group b E => g.val.toFun)
    (fun _ _ he => Subtype.ext (LinearEquiv.ext (congrFun he)))
  MulEquiv.ofBijective (D.twistHom τ) (Finite.injective_iff_bijective.mp (D.twist_injective τ))

theorem twist_positive (i : b.support) (a : E) :
    D.twist τ ⟨_,positive_mem i a⟩ = ⟨_,positive_mem (D.base i) (τ a)⟩ := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := (D.action τ).surjective y
  exact (D.twist_spec τ ⟨_,positive_mem i a⟩ x).symm.trans (D.action_positive τ i a x)

theorem twist_negative (i : b.support) (a : E) :
    D.twist τ ⟨_,negative_mem i a⟩ = ⟨_,negative_mem (D.base i) (τ a)⟩ := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := (D.action τ).surjective y
  exact (D.twist_spec τ ⟨_,negative_mem i a⟩ x).symm.trans (D.action_negative τ i a x)

end Diagram
end GI.Geck
end
