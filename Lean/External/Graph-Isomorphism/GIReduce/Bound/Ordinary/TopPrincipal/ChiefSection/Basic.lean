module

public import GITheory.Group.Services.Chief
public import GITheory.Algebra.Finite.Projective
public import GITheory.Algebra.Finite.Solvable.Conjugation
public import GITheory.Vector.Affine.Principal.FieldAction
public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Factor

@[expose] public section

/-!
# Projective actions attached to a chief step

The kernel of the quotient map is the lower group. The action on
the quotient is by left conjugation, while operators act on vectors
on the right. Thus a conjugated operator is indexed by the action
of the inverse group element.
-/

namespace GI.Vector.Coordinates.ChiefSection

open GI.FiniteAlgebra GI.ChiefStep Module

variable {F G V X : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup X] [Module F X]

def algebra (ρ : LinearRight F G V) (U : Subgroup G) :=
  Algebra.adjoin F (Set.range fun u : U => ρ.act u.val)

theorem act_mem (ρ : LinearRight F G V) {U : Subgroup G} {u : G} (hu : u ∈ U) :
    ρ.act u ∈ algebra ρ U :=
  Algebra.subset_adjoin ⟨⟨u,hu⟩,rfl⟩

theorem algebra_le (ρ : LinearRight F G V) {L U : Subgroup G} (h : L ≤ U) :
    algebra ρ L ≤ algebra ρ U := by
  apply Algebra.adjoin_le
  rintro _ ⟨u,rfl⟩
  exact act_mem ρ (h u.property)

theorem normalizes (ρ : LinearRight F G V) (U : Subgroup G) [U.Normal] :
    ρ.Normalizes (algebra ρ U) := by
  apply ρ.normalizes_adjoin
  rintro g _ ⟨u,rfl⟩
  rw [ρ.onEnd_act]
  exact ⟨⟨_,Subgroup.Normal.conj_mem' inferInstance _ u.property g⟩,rfl⟩

theorem span (ρ : LinearRight F G V) (U : Subgroup G) :
    (algebra ρ U).toSubmodule = Submodule.span F (Set.range fun u : U => ρ.act u.val) := by
  let S : Submonoid (End F V) := {
    carrier := Set.range fun u : U => ρ.act u.val
    one_mem' := ⟨1,ρ.act_one_op⟩
    mul_mem' := by
      rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
      exact ⟨v*u,ρ.act_mul_op v.val u.val⟩ }
  rw [algebra,Algebra.adjoin_eq_span]
  exact congrArg (fun H : Submonoid (End F V) => Submodule.span F (H : Set (End F V))) S.closure_eq

variable (L U : Subgroup G) [L.Normal]

abbrev project : U →* sectionGroup L U := (QuotientGroup.mk' L).subgroupMap U

theorem project_onto : Function.Surjective (project L U) :=
  (QuotientGroup.mk' L).subgroupMap_surjective U

theorem project_kernel (u : U) : project L U u = 1 ↔ u.val ∈ L :=
  Subtype.ext_iff.trans (QuotientGroup.eq_one_iff u.val)

variable [U.Normal]

def conjugation : G →* MulAut (sectionGroup L U) :=
  let _ := section_normal (B := L) (U := U)
  MulAut.conjNormal.comp (QuotientGroup.mk' L)

theorem conjugation_project (g : G) (u : U) :
    conjugation L U g (project L U u) =
      project L U ⟨g*u.val*g⁻¹,Subgroup.Normal.conj_mem _ u.property g⟩ := by
  apply Subtype.ext
  change QuotientGroup.mk' L g * QuotientGroup.mk' L u.val * (QuotientGroup.mk' L g)⁻¹ =
    QuotientGroup.mk' L (g*u.val*g⁻¹)
  rw [map_mul,map_mul,map_inv]

variable (ρ : LinearRight F G V)

structure Action (ρ : LinearRight F G V) (L U : Subgroup G) [L.Normal] [U.Normal]
    (f : End F X →ₐ[F] End F V) where
  σ : ProjectiveRight F G X
  τ : ProjectiveRight F (sectionGroup L U) X
  implements : ∀ g a, f ((σ.act g).conj a) = ρ.onEnd.act g (f a)
  agrees : ∀ u : U, ∃ c : Fˣ, ∀ x, τ.act (project L U u) x = (c : F) • σ.act u.val x
  full : Submodule.span F (Set.range fun t => (τ.act t).toLinearMap) = ⊤
  faithful : ∀ t, (∃ c : Fˣ, ∀ x, τ.act t x = (c : F) • x) → t = 1
  normalized : ∀ g t, ∃ c : Fˣ, (σ.act g).conj (τ.act t).toLinearMap =
    (c : F) • (τ.act (conjugation L U g⁻¹ t)).toLinearMap

end GI.Vector.Coordinates.ChiefSection
