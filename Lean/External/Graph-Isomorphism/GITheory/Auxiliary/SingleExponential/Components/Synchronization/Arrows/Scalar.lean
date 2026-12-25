module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Spread
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Commutant

@[expose] public section

/-!
# The commutant in prime and center coordinates

The commutant is stored as a subalgebra in the original coordinates.
The derived subgroup of a leaf stabilizer acts on it by linear algebra
automorphisms over the full corner center.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components.Subfields
open Ideals Aggregate Module SmallRoot

section Center

variable {F C : Type} [Field F] [Ring C] [Algebra F C]

scoped instance field [IsSimpleRing C] : Field (Subalgebra.center F C) := centerFieldOfSimple

scoped instance overCenter : Algebra (Subalgebra.center F C) C :=
  (Subalgebra.center F C).val.toAlgebra' fun x y => x.property.comm y

scoped instance centerTower : IsScalarTower F (Subalgebra.center F C) C :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- Commute with the given algebra, keeping the original scalar field. -/
def operators (E : Subalgebra F C) : Subalgebra F C :=
  Subalgebra.centralizer F (E : Set C)

theorem center_le_operators (E : Subalgebra F C) : Subalgebra.center F C ≤ operators E :=
  Subalgebra.center_le_centralizer _ _

scoped instance overOperators (E : Subalgebra F C) :
    Algebra (Subalgebra.center F C) (operators E) :=
  (Subalgebra.inclusion (center_le_operators E)).toAlgebra' fun x y =>
    Subtype.ext (x.property.comm y.val)

scoped instance operatorTower (E : Subalgebra F C) :
    IsScalarTower F (Subalgebra.center F C) (operators E) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

def embed (E : Subalgebra F C) : operators E →ₐ[Subalgebra.center F C] C where
  toRingHom := (operators E).val.toRingHom
  commutes' _ := rfl

theorem operator_properties [Finite F] [Finite C] [IsSimpleRing C] (E : Subalgebra F C)
    [IsSemisimpleRing E] (lin : Subalgebra.center F C ≤ E) (proper : E ≠ ⊤) :
    IsSemisimpleRing (operators E) ∧ ¬ (embed E).range ≤ ⊥ := by
  let K := subOverCenter E lin
  have : IsSemisimpleRing K := inferInstanceAs (IsSemisimpleRing E)
  have hk : K ≠ ⊤ := fun h => proper (top_unique fun _ _ => h.ge Algebra.mem_top)
  obtain ⟨h, ne⟩ := commutant_semisimple_and_ne_bot (F := F) (A := C) K hk
  exact ⟨h, fun le => ne (bot_unique fun t ht => le ⟨⟨t, ht⟩, rfl⟩)⟩

theorem mem_scalars (t : C) :
    t ∈ (⊥ : Subalgebra (Subalgebra.center F C) C) ↔ t ∈ Subalgebra.center F C := by
  rw [Algebra.mem_bot]
  exact ⟨by rintro ⟨r, rfl⟩; exact r.property, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

end Center

section Stabilizer

variable {F G I Z : Type} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    {M : Motion F ρ C} {σ : RightAction G Z} {c : Z → I}
    (D : Leaves M σ c) (z : Z)

theorem operator_commutes (x : operators (D.K z)) : Commutes D z x.val :=
  fun a ha => (x.property a ha).symm

/-- The restriction of the corrected pullback to the leaf commutant. -/
def stabilizerAction : σ.stabilizer z →* (operators (D.K z) ≃ₐ[F] operators (D.K z)) := by
  let e (g : σ.stabilizer z) : σ.act z g.val = z := (σ.mem_stabilizer _ _).mp g.property
  have h (g : σ.stabilizer z) (x : C (c z)) :
      x ∈ operators (D.K z) ↔ carry D (e g) x ∈ operators (D.K z) := by
    have hc (t : C (c z)) : t ∈ operators (D.K z) ↔ Commutes D z t :=
      ⟨fun ht a ha => (ht a ha).symm, fun ht a ha => (ht a ha).symm⟩
    rw [hc, hc]
    exact carry_commutes D _ _
  let a (g : σ.stabilizer z) : operators (D.K z) ≃ₐ[F] operators (D.K z) :=
    { toFun x := ⟨carry D (e g) x.val, (h g x.val).mp x.property⟩
      invFun x := ⟨(carry D (e g)).symm x.val, (h g _).mpr (by
        rw [AlgEquiv.apply_symm_apply]; exact x.property)⟩
      left_inv x := Subtype.ext ((carry D (e g)).symm_apply_apply _)
      right_inv x := Subtype.ext ((carry D (e g)).apply_symm_apply _)
      map_mul' x y := Subtype.ext (map_mul _ x.val y.val)
      map_add' x y := Subtype.ext (map_add _ x.val y.val)
      commutes' r := Subtype.ext ((carry D (e g)).commutes r) }
  exact
    { toFun := a
      map_one' := AlgEquiv.ext fun x => Subtype.ext (carry_one D (operator_commutes D z x))
      map_mul' g h := AlgEquiv.ext fun x =>
        Subtype.ext (carry_chain D (e g) (e h) (operator_commutes D z x)) }

theorem stabilizerAction_apply (g : σ.stabilizer z) (x : operators (D.K z)) :
    (stabilizerAction D z g x).val =
      carry D ((σ.mem_stabilizer z g.val).mp g.property) x.val := rfl

variable [∀ i, IsSimpleRing (C i)] [∀ i, Finite (C i)]

/-- On the derived subgroup the field motion is trivial, even when the
action of this subgroup on the leaves has a kernel. -/
theorem fixed_scalar (g : commutator (σ.stabilizer z)) (r : Subalgebra.center F (C (c z))) :
    stabilizerAction D z g.val (algebraMap _ (operators (D.K z)) r) =
      algebraMap _ (operators (D.K z)) r := by
  have : Finite (Subalgebra.center F (C (c z))) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  have h : centerMotionHom D z g.val = 1 :=
    commutator_le_ker_ringEquiv (centerMotionHom D z) g.property
  let e := (σ.mem_stabilizer z g.val.val).mp g.val.property
  have he : M.pull (path D e) r.val = r.val :=
    congrArg Subtype.val (DFunLike.congr_fun h r)
  apply Subtype.ext
  change (D.U z g.val.val).val * M.pull (path D e) r.val *
    ((D.U z g.val.val)⁻¹).val = r.val
  rw [he, (Subalgebra.mem_center_iff.mp r.property), mul_assoc, Units.mul_inv, mul_one]

def derivedAction : commutator (σ.stabilizer z) →*
    (operators (D.K z) ≃ₐ[Subalgebra.center F (C (c z))] operators (D.K z)) where
  toFun g := AlgEquiv.ofRingEquiv (f := (stabilizerAction D z g.val).toRingEquiv)
    (fixed_scalar D z g)
  map_one' := AlgEquiv.ext fun x =>
    show stabilizerAction D z 1 x = x by rw [map_one]; rfl
  map_mul' g h := AlgEquiv.ext fun x =>
    show stabilizerAction D z (g.val * h.val) x =
      stabilizerAction D z g.val (stabilizerAction D z h.val x) by rw [map_mul]; rfl

end Stabilizer

end GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
