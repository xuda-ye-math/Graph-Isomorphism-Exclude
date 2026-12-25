module

public import GITheory.Abelian.Types.Orthogonal

@[expose] public section

/-!
# Combining independent lifts of one top

A row family with common top gives a linear equivalence. Its inverse
uses the inverse top permutation and the inverse of each original lift.
-/

namespace GI.Abelian.Types.Projection

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V Q : Type*} [Field F] [Group G] [Group Q]
    [AddCommGroup V] [Module F V] {H : Subgroup G} [H.Normal]
    (p : Projection H Q) (ρ : LinearRight F G V)

variable [Finite V] [Fintype (Index ρ H)] (q : Q) (f : Index ρ H → G)
    (hf : ∀ a, p.π (f a) = q)

def backward (a : Index ρ H) := (f ((p.labels ρ).act a q⁻¹))⁻¹

omit [Finite V] [Fintype (Index ρ H)] in
include hf in
theorem backward_top (a : Index ρ H) : p.π (p.backward ρ q f a) = q⁻¹ := by
  rw [backward,map_inv,hf]

include hf in
theorem combine_left_inv :
    Function.LeftInverse (combine ρ (p.backward ρ q f)) (combine ρ f) := by
  suffices (combine ρ (p.backward ρ q f)).comp (combine ρ f) = LinearMap.id from
    LinearMap.congr_fun this
  apply linear_ext ρ
  intro a v hv
  rw [LinearMap.comp_apply,combine_apply ρ f a hv,combine_apply ρ _ _
    (moved a (f a) hv),backward,← p.labels_apply,hf,RightAction.act_inv]
  exact ρ.vectors.act_inv v (f a)

include hf in
theorem combine_right_inv :
    Function.RightInverse (combine ρ (p.backward ρ q f)) (combine ρ f) := by
  have ht := p.combine_left_inv ρ q⁻¹ (p.backward ρ q f) (p.backward_top ρ q f hf)
  have he : p.backward ρ q⁻¹ (p.backward ρ q f) = f := by
    funext a
    rw [backward,backward,inv_inv,inv_inv,RightAction.act_inv]
  rwa [he] at ht

def stitch : p.enlarged ρ :=
  ⟨(q,LinearEquiv.symm {
    toLinearMap := combine ρ f
    invFun := combine ρ (p.backward ρ q f)
    left_inv := p.combine_left_inv ρ q f hf
    right_inv := p.combine_right_inv ρ q f hf }),
    fun a => ⟨f a,hf a,fun _ hv => (combine_apply ρ f a hv).symm⟩⟩

theorem stitch_top : p.top ρ (p.stitch ρ q f hf) = q := rfl

theorem stitch_act (a : Index ρ H) {v : V} (hv : v ∈ part a) :
    (p.linear ρ).act (p.stitch ρ q f hf) v = ρ.act (f a) v :=
  combine_apply ρ f a hv

end GI.Abelian.Types.Projection
