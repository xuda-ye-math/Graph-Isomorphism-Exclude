module

public import GITheory.Group.Height.Outer.PSU.Levi.Projective
public import GITheory.Group.Height.Outer.PSU.Levi.Fixed
public import GITheory.Group.Height.Outer.PSU.Matrix.Power

@[expose] public section

/-!
# Translations form the normal p-core of the root normalizer

A normal p-subgroup of the projective normalizer can have a larger
inverse image in the cover. The central kernel acts trivially in the
normalized representation, so its middle image is still a p-group.
This argument requires no assumption on the order of the center.
-/

namespace GI.Height.OuterBudget.Unitary.Levi

open Subgroup

variable {F ι T : Type*} [Field F] [StarRing F] [Fintype ι] [Group T]
    (q : SU ι F →* T) (A : Subgroup T)

noncomputable def liftToLine : Subgroup (parabolic ι F) :=
  A.comap (q.comp (parabolic ι F).subtype)

theorem lift_normal (hn : normalizer (root q : Set T) ≤ normalizer (A : Set T)) :
    (liftToLine q A).Normal := by
  constructor
  intro x hx g
  change q (g.val * x.val * g.val⁻¹) ∈ A
  rw [map_mul, map_mul, map_inv]
  exact (mem_normalizer_iff.mp (hn (normalizes q g.property)) _).mp hx

theorem lift_pgroup (hk : q.ker ≤ center (SU ι F)) {z : F} (hz : star z ≠ z)
    {p : ℕ} (hp : IsPGroup p A) :
    IsPGroup p ((liftToLine q A).map representation) := by
  rintro ⟨_,g,hg,rfl⟩
  obtain ⟨k,h⟩ := hp ⟨q g.val,hg⟩
  have he : (g ^ (p ^ k)).val ∈ q.ker := by
    rw [MonoidHom.mem_ker, Subgroup.coe_pow, map_pow]
    exact congrArg Subtype.val h
  obtain ⟨c,hc,hs⟩ := central_scalar hz _ (hk he)
  refine ⟨k,Subtype.ext ?_⟩
  rw [Subgroup.coe_pow, Subgroup.coe_one]
  change representation g ^ (p ^ k) = 1
  rw [← map_pow]
  exact scalar_kernel _ c hc hs

variable [Finite F] [Nonempty ι] [IsSimpleGroup T] [Group.IsPerfect T]

theorem pcore (hq : Function.Surjective q) (hk : q.ker ≤ center (SU ι F))
    {z : F} (hz : star z ≠ z) (ha : A ≤ normalizer (root q : Set T))
    (hn : normalizer (root q : Set T) ≤ normalizer (A : Set T))
    (hp : IsPGroup (ringChar F) A) : A ≤ translations q := by
  have he := normal_kernel (liftToLine q A) hz (lift_normal q A hn)
    (lift_pgroup q A hk hz hp)
  intro t ht
  obtain ⟨g,rfl⟩ := hq t
  let a : parabolic ι F := ⟨g,of_normalizes q hk hz (ha ht)⟩
  have hu : a ∈ liftToLine q A := ht
  exact kernel_translation q hq (g := a) (he hu)

end GI.Height.OuterBudget.Unitary.Levi
