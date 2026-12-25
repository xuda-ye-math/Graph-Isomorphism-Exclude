module

public import GITheory.Auxiliary.Residue.Spatial
public import GIReduce.Auxiliary.Residue.Certificate
public import GIReduce.Auxiliary.Residue.Color

@[expose] public section

/-!
# Transporting labels by the computed source action

The isomorphism at the identity provides the final identification.
The source action at g, followed by that identification, agrees with
the unique extension at g. Hence the source action permutes the
primitive central idempotents.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra TensorProduct
open scoped Pointwise

variable {F D : Type*} [Field F] [AddCommGroup D] [Module F D]
variable {G : Type*} [Group G]
variable {W X : Type*} [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]

open GI.Position.Batches GI.FiniteAlgebra.Transport

namespace Rule

variable (P : Rule F G D (End F W) (End F X))

namespace Certificate

variable {P} {n : ℕ} (z : P.Certificate n)

def identify : z.data.U ≃ₗ[F] P.subject :=
  LinearEquiv.ofEq _ _ z.spans

def action : LinearRight F G P.subject where
  act g := z.identify.toLinearMap.comp
    ((z.data.action.act g).comp z.identify.symm.toLinearMap)
  act_one x := by
    change z.identify (z.data.action.act 1 (z.identify.symm x)) = x
    rw [z.data.action.act_one,z.identify.apply_symm_apply]
  act_mul g h x := by
    change z.identify (z.data.action.act (g*h) (z.identify.symm x)) =
      z.identify (z.data.action.act h (z.identify.symm
        (z.identify (z.data.action.act g (z.identify.symm x)))))
    rw [z.identify.symm_apply_apply,z.data.action.act_mul]

def finalMap : P.subject →ₗ[F] End F X := z.data.last.comp z.identify.symm.toLinearMap

theorem value {g : G} {u : P.subject ≃ₐ[F] P.target} (hu : P.Extends g u) (x : P.subject) :
    z.finalMap (z.action.act g x) = (u x).val := by
  change z.data.last (z.identify.symm
    (z.identify (z.data.action.act g (z.identify.symm x)))) = _
  rw [z.identify.symm_apply_apply]
  exact (z.evaluate hu x).symm

theorem fixed {v : P.subject ≃ₐ[F] P.target} (hv : P.Extends 1 v) (x : P.subject) :
    (v x).val = z.finalMap x :=
  (z.value hv x).symm.trans (congrArg _ (z.action.act_one _))

theorem permutes : Color.Permutes z.action := by
  intro g e
  obtain ⟨u,hu,_⟩ := z.unique g
  obtain ⟨v,hv,_⟩ := z.unique 1
  have h : v (z.action.act g e.val) = u e.val :=
    Subtype.ext ((z.fixed hv _).trans (z.value hu e.val))
  have he : z.action.act g e.val = v.symm (u e.val) := by rw [← h,v.symm_apply_apply]
  rw [he]
  exact (e.property.map u.toRingEquiv).map v.symm.toRingEquiv

def exactColors (g : G) :=
  ∀ e : Label P.subject, weight e.val.val = weight (z.finalMap (z.action.act g e.val))

theorem exact_iff {g : G} {u : P.subject ≃ₐ[F] P.target} (hu : P.Extends g u) :
    z.exactColors g ↔ Ranked (P := P) u := by
  simp only [exactColors,Ranked,z.value hu]

theorem test_iff [Finite F] [Finite W] [Finite X] [Finite P.subject]
    [IsSemisimpleRing P.subject] (g : G) :
    z.exactColors g ↔ P.spatial g := by
  obtain ⟨u,hu,_⟩ := z.unique g
  rw [z.exact_iff hu]
  exact ⟨spatial_of_ranked hu,fun h => h.ranked hu⟩

end Certificate

end Rule

end GI.Auxiliary.Residue
