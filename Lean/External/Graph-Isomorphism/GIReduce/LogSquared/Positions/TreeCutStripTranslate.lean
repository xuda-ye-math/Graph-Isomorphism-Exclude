module

public import GIReduce.LogSquared.Positions.TreeCutStripReduce

@[expose] public section

/-!
# Restrict and translate a block after any earlier successful comparison
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {F V W R G : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup R] [Module F R] [Group G]
variable (A : Strip F G V W) (u : G → (R →ₗ[F] V))
variable (a : G → (End F R)ˣ) (d : G → (W →ₗ[F] R))
    (m n : Arrays F R W V)

variable (ho : RawLaws A u a d)

theorem raw_step (g : G) : g ∈ rawLabels A u a d m (rawMove A u a d m g) :=
  ⟨1,0,pure_one _⟩

include ho in
theorem raw_one (t : Arrays F R W V) :
    (1 : G) ∈ rawLabels A u a d m t ↔ t ∈ pureOrbit m := by
  obtain ⟨c,e,h⟩ := ho.one m
  have he : pureOrbit (rawMove A u a d m 1) = pureOrbit m := by
    exact (pure_orbit_eq _ c e).symm.trans (congrArg pureOrbit h)
  exact Set.ext_iff.mp he t

include ho in
theorem raw_reverse (g : G) : g ∈ rawLabels A u a d (rawMove A u a d n g⁻¹) n := by
  let r := rawMove A u a d n g⁻¹
  have he := ho.mul (raw_step A u a d n g⁻¹) (raw_step A u a d r g)
  rw [inv_mul_cancel,raw_one A u a d n ho] at he
  obtain ⟨c,e,h⟩ := he
  change n ∈ pureOrbit (rawMove A u a d r g)
  rw [← h,pure_orbit_eq]
  exact ⟨1,0,pure_one n⟩

include ho in
theorem raw_translate (g t : G) :
    g*t ∈ rawLabels A u a d m n ↔
    g ∈ rawLabels A u a d m (rawMove A u a d n t⁻¹) := by
  refine ⟨fun h => ?_,fun h => ho.mul h (raw_reverse A u a d n ho t)⟩
  have he := ho.mul h (raw_step A u a d n t⁻¹)
  rwa [mul_inv_cancel_right] at he

variable (B : Subgroup G)

def stripRestrict : Strip F B V W where
  left := A.left.comap B.subtype
  right g := A.right g.val
  offset g := A.offset g.val

include ho in
theorem raw_restrict :
    RawLaws (stripRestrict A B) (u ∘ B.subtype) (a ∘ B.subtype) (d ∘ B.subtype) where
  one := ho.one
  mul := fun h₁ h₂ => ho.mul h₁ h₂

include ho in
theorem raw_local (t : G) :
    rawLabels (stripRestrict A B) (u ∘ B.subtype) (a ∘ B.subtype) (d ∘ B.subtype)
      m (rawMove A u a d n t⁻¹) = {g : B | g.val*t ∈ rawLabels A u a d m n} := by
  ext g
  exact (raw_translate A u a d m n ho g.val t).symm

end Cut

end Mixed
end GI.LogSquared.Positions
end

