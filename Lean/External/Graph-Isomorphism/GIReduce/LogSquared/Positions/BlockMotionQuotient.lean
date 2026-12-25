module

public import GIReduce.LogSquared.Positions.BlockMotionLaw
public import GITheory.Algebra.Finite.Blocks

@[expose] public section

/-!
# Transport of the two defects through a semisimple chart
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

variable {G A P : Type} [Group G] [Ring A] [Ring P] {σ : G → A ≃+* A}
    {N : Subgroup G}

theorem Law.descend (H : Law σ N) (q : A →+* P) (onto : Function.Surjective q)
    (τ : G → P ≃+* P) (he : ∀ g x, τ g (q x) = q (σ g x)) : Law τ N := by
  constructor
  · intro g h
    obtain ⟨u,hu⟩ := H.product g h
    refine ⟨Units.map q.toMonoidHom u,fun y => ?_⟩
    obtain ⟨x,rfl⟩ := onto y
    rw [he,he,he,hu,map_mul,map_mul]
    rfl
  · intro g hg
    obtain ⟨u,hu⟩ := H.kernel g hg
    refine ⟨Units.map q.toMonoidHom u,fun y => ?_⟩
    obtain ⟨x,rfl⟩ := onto y
    rw [he,hu,map_mul,map_mul]
    rfl

variable (e : (A ⧸ Ring.jacobson A) ≃+* P)
def project : A →+* P := e.toRingHom.comp (Ideal.Quotient.mk _)

theorem project_surjective : Function.Surjective (project e) :=
  e.surjective.comp Ideal.Quotient.mk_surjective

def reduced (f : A ≃+* A) : P ≃+* P :=
  e.symm.trans ((Ideal.quotientEquiv _ _ f (by
    rw [← Ideal.jacobson_bot,Ideal.map_jacobson_of_bijective (f := (f : A →+* A))
      f.bijective,Ideal.map_bot])).trans e)

theorem reduced_apply (f : A ≃+* A) (x : A) :
    reduced e f (project e x) = project e (f x) := by
  simp only [reduced, project, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.trans_apply, RingEquiv.symm_apply_apply,
    Ideal.quotientEquiv_mk]

theorem Law.reduced (H : Law σ N) : Law (fun g => Motion.reduced e (σ g)) N :=
  H.descend (project e) (project_surjective e) _ (fun g => reduced_apply e (σ g))

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

