module

public import GITheory.Auxiliary.SingleExponential.Components.Endpoints

@[expose] public section

/-!
# Computing endpoint projections by linear preimages

The inclusion of a corner is linear even though its identity differs
from the ambient identity. Restricting the two multiplication maps to
these inclusions removes every coordinate outside the rectangle.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components

open GI.FiniteAlgebra GI.Auxiliary.Residue

section

variable (F : Type*) [Field F] {A : Type*} [Ring A] [Algebra F A] (i : Label A)

def inject : Corner i →ₗ[F] A where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' c a := by
    have h := ((Subsemigroup.mem_corner_iff i.property.1).mp a.property).1
    rw [RingHom.id_apply,Algebra.smul_def,Algebra.smul_def]
    change algebraMap F A c * i.val * a.val = _
    rw [mul_assoc,h]

theorem inject_injective : Function.Injective (inject F i) := Subtype.val_injective

theorem inject_range :
    LinearMap.range (inject F i) = LinearMap.range (LinearMap.mulRight F i.val) := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a.val,((Subsemigroup.mem_corner_iff i.property.1).mp a.property).2⟩
  · rintro ⟨a,rfl⟩
    exact ⟨project F i a,rfl⟩

end

namespace Endpoints

variable {F G W : Type*} [Field F] [Group G] [Ring W] [Algebra F W]
    (P R : Family F G W) (x : W) (z : Address P R)

def pre : Corner z.1 →ₗ[F] W :=
  (LinearMap.mulRight F (cut P R z x)).comp
    (R.coeff.val.toLinearMap.comp (inject F z.1))

def post : Corner z.2 →ₗ[F] W :=
  (LinearMap.mulLeft F (cut P R z x)).comp
    (P.coeff.val.toLinearMap.comp (inject F z.2))

theorem left_space :
    (left P R x z).toSubmodule = (LinearMap.range (post P R x z)).comap (pre P R x z) := by
  ext b
  change b ∈ left P R x z ↔ ∃ a : Corner z.2,
    cut P R z x * a.val.val = b.val.val * cut P R z x
  rw [mem_left]
  exact exists_congr fun _ => eq_comm

theorem right_space :
    (right P R x z).toSubmodule = (LinearMap.range (pre P R x z)).comap (post P R x z) := by
  ext a
  exact mem_right P R x z a

theorem left_range {V : Submodule F W} (h : Invariant P R V) (hx : x ∈ V) :
    LinearMap.range (pre P R x z) ≤ piece P R V z := by
  rintro _ ⟨b,rfl⟩
  exact h.left_piece _ _ (h.cut_mem z hx) _ b.val.property

theorem right_range {V : Submodule F W} (h : Invariant P R V) (hx : x ∈ V) :
    LinearMap.range (post P R x z) ≤ piece P R V z := by
  rintro _ ⟨a,rfl⟩
  exact h.right_piece _ _ (h.cut_mem z hx) _ a.val.property

end Endpoints

end GI.Auxiliary.SingleExponential.Components
