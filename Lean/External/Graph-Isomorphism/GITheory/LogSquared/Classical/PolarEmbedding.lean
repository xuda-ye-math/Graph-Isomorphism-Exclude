module

public import GITheory.LogSquared.Classical.PolarFrame

@[expose] public section

/-!
# Extension by the identity on a hyperbolic plane
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

open GI.Height.OuterBudget.Quad
noncomputable section

variable (P : Plane Q)

def extendMap : (P.rest ≃ₗ[F] P.rest) →* (W ≃ₗ[F] W) where
  toFun g := transport P.coords (block g)
  map_one' := map_one (transport P.coords)
  map_mul' g h := (transport P.coords).map_mul (block g) (block h)

def extend : omegaGroup P.tail →* omegaGroup Q := by
  have hm : (group P.tail).map (extendMap P) ≤ group Q := by
    rintro _ ⟨a,ha,rfl⟩
    exact Levi.transport_mem P (block_mem ha)
  have hl : (omegaGroup P.tail).map (extendMap P) ≤ omegaGroup Q := by
    unfold omegaGroup
    rw [Subgroup.map_commutator]
    exact Subgroup.commutator_mono hm hm
  exact ((extendMap P).comp (omegaGroup P.tail).subtype).codRestrict (omegaGroup Q)
    (fun a => hl ⟨_,a.property,rfl⟩)

theorem extend_apply (h : omegaGroup P.tail) (a b : F) (v : P.rest) :
    (extend P h).val (a • P.u + b • P.v + v.val) =
      a • P.u + b • P.v + (h.val v).val := by
  change P.coords (block h.val (P.coords.symm (P.coords ((a,b),v)))) = _
  rw [P.coords.symm_apply_apply]
  rfl

theorem extend_u (h : omegaGroup P.tail) : (extend P h).val P.u = P.u := by
  simpa using extend_apply P h 1 0 0

theorem extend_v (h : omegaGroup P.tail) : (extend P h).val P.v = P.v := by
  simpa using extend_apply P h 0 1 0

theorem extend_rest (h : omegaGroup P.tail) (v : P.rest) :
    (extend P h).val v.val = (h.val v).val := by
  simpa using extend_apply P h 0 0 v

def outer (D : Plane P.tail) : Plane Q :=
  ⟨D.u.val,D.v.val,D.left,D.right,D.dual⟩

theorem outer_mem (D : Plane P.tail) (v : P.rest) (hv : v ∈ D.rest) :
    v.val ∈ (outer P D).rest :=
  ((outer P D).mem_rest _).mpr ((D.mem_rest _).mp hv)

theorem inner_mem (D : Plane P.tail) :
    P.u ∈ (outer P D).rest ∧ P.v ∈ (outer P D).rest := by
  obtain ⟨ha,hb⟩ := (P.mem_rest _).mp D.u.property
  obtain ⟨hc,hd⟩ := (P.mem_rest _).mp D.v.property
  rw [(outer P D).mem_rest,(outer P D).mem_rest]
  exact ⟨⟨(polar_comm Q _ _).trans ha,(polar_comm Q _ _).trans hc⟩,
    ⟨(polar_comm Q _ _).trans hb,(polar_comm Q _ _).trans hd⟩⟩

end

end GI.LogSquared.Classical.Polar
