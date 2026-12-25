module

public import GITheory.Auxiliary.SingleExponential.Components.Demand

@[expose] public section

/-!
# Simultaneous linear tests on one side

A row at a center prescribes a right translate of its coefficient
algebra. The intersection is formed in the original coefficient
coordinates, so repeated occurrences impose simultaneous conditions.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Common

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators

variable {F G W Z : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {B : Family F G W} {σ : RightAction G Z} {c : Z → B.Center}
    (D : Leaves B.motion σ c)

abbrev Values (c : Z → B.Center) := ∀ z, (Corner (c z))ˣ

def row (v : Values c) (z : Z) : B.coeff →ₗ[F] Corner (c z) :=
  (LinearMap.mulRight F ((v z)⁻¹).val).comp (project F (c z)).toLinearMap

def space (v : Values c) : Submodule F B.coeff :=
  ⨅ z : Z, (D.K z).toSubmodule.comap (row v z)

theorem mem (v : Values c) (a : B.coeff) :
    a ∈ space D v ↔ ∀ z, project F (c z) a * ((v z)⁻¹).val ∈ D.K z :=
  Submodule.mem_iInf _

def joint : Subalgebra F B.coeff :=
  ⨅ z : Z, (D.K z).comap (project F (c z))

theorem test (a : B.coeff) : a ∈ joint D ↔ ∀ z, project F (c z) a ∈ D.K z :=
  Algebra.mem_iInf

theorem homogeneous : (joint D).toSubmodule = space D 1 := by
  ext a
  change a ∈ joint D ↔ _
  simp only [test,mem,Pi.one_apply,inv_one,Units.val_one,mul_one]

theorem proper (z : Z) : joint D ≠ ⊤ := by
  intro h
  apply D.proper z
  apply top_unique
  intro b _
  obtain ⟨a,rfl⟩ := project_surjective F (c z) b
  exact (test D a).mp (h.ge Algebra.mem_top) z

def algebra : Subalgebra F W := (joint D).map B.coeff.val

theorem inside : algebra D ≤ B.coeff := by
  rintro _ ⟨a,_,rfl⟩
  exact a.property

theorem project_iff (a : B.coeff) : a.val ∈ algebra D ↔ a ∈ joint D := by
  refine ⟨?_,fun h => ⟨_,h,rfl⟩⟩
  rintro ⟨b,h,e⟩
  exact (show b = a from Subtype.ext e) ▸ h

theorem strict (z : Z) : algebra D < B.coeff := by
  refine ⟨inside D,fun h => proper D z (top_unique ?_)⟩
  exact fun a _ => (project_iff D a).mp (h a.property)

variable {D} {v : Values c} {u : B.coeffˣ}

theorem translate (hu : u.val ∈ space D v) (a : B.coeff) :
    a ∈ joint D ↔ a * u.val ∈ space D v := by
  rw [test,mem]
  have e := (mem D v _).mp hu
  constructor
  · intro h z
    rw [map_mul,mul_assoc]
    exact (D.K z).mul_mem (h z) (e z)
  · intro h z
    let w := B.localize (c z) u * (v z)⁻¹
    have hw : w.val ∈ D.K z := e z
    have ha : project F (c z) a * w.val ∈ D.K z := by
      have he := h z
      rw [map_mul,mul_assoc] at he
      exact he
    have r := (D.K z).mul_mem ha (Projection.inverse_mem (D.K z) hw)
    rwa [mul_assoc,Units.mul_inv,mul_one] at r

end GI.Auxiliary.SingleExponential.Components.Common
