module

public import GITheory.Auxiliary.SingleExponential.Operators.Orbit
public import GITheory.Auxiliary.SingleExponential.Rectangle.Inner

@[expose] public section

/-!
# Linear intertwiners for automorphisms of a simple factor

Only the solution space of a linear system is needed. An implementing
unit certifies the dimension bound but is never selected by the algorithm.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Escape

open GI.FiniteAlgebra Module
open scoped commutatorElement

variable {F G A : Type} [Field F] [Group G] [Ring A] [Algebra F A]
    (ρ : G →* A ≃ₐ[F] A) (J : Subalgebra F A) {g : G}

def inter (g : G) : Submodule F A where
  carrier := {z | ∀ b, ρ g b * z = z * b}
  add_mem' := by
    intro x y hx hy b
    rw [mul_add,add_mul,hx b,hy b]
  zero_mem' b := by rw [mul_zero,zero_mul]
  smul_mem' a x hx b := by rw [mul_smul_comm,smul_mul_assoc,hx b]

theorem inter_one {z : A} : z ∈ inter ρ 1 ↔ ∀ b, b * z = z * b := by
  simp [inter]

theorem inter_conj {z : A} (hz : z ∈ inter ρ g) (t : G) :
    ρ t z ∈ inter ρ (MulAut.conj t g) := by
  intro b
  obtain ⟨b,rfl⟩ := (ρ t).surjective b
  rw [MulAut.conj_apply,← AlgEquiv.mul_apply,← map_mul,inv_mul_cancel_right,
    map_mul,AlgEquiv.mul_apply,← map_mul,← map_mul,hz b]

variable [Finite A]

/-- The subgroup implemented by units of the smaller algebra. -/
def controlled : Subgroup G where
  carrier := {g | ∃ u : Aˣ, u.val ∈ J ∧ ∀ b, ρ g b = u.val * b * (u⁻¹).val}
  one_mem' := ⟨1,J.one_mem,by simp⟩
  mul_mem' := by
    rintro s t ⟨u,hu,eu⟩ ⟨v,hv,ev⟩
    refine ⟨u*v,J.mul_mem hu hv,fun b => ?_⟩
    rw [map_mul,AlgEquiv.mul_apply,ev,eu,mul_inv_rev,Units.val_mul,Units.val_mul]
    simp only [mul_assoc]
  inv_mem' := by
    rintro s ⟨u,hu,eu⟩
    refine ⟨u⁻¹,Projection.inverse_mem J hu,fun b => ?_⟩
    obtain ⟨b,rfl⟩ := (ρ s).surjective b
    rw [← AlgEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one,eu,inv_inv]
    simp only [AlgEquiv.one_apply,mul_assoc,Units.inv_mul,Units.inv_mul_cancel_left,mul_one]

variable [IsSimpleRing A]

theorem inner (s t : G) :
    ∃ u : Aˣ, ∀ b, ρ ⁅s,t⁆ b = u.val * b * (u⁻¹).val := by
  let _ : IsSemisimpleRing A :=
    IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr isArtinian_of_finite
  obtain ⟨u,hu⟩ := commutator_inner (ρ s).toRingEquiv (ρ t).toRingEquiv
    (Rectangle.fixes _) (Rectangle.fixes _)
  refine ⟨u,fun b => ?_⟩
  rw [map_commutatorElement,commutatorElement_def]
  exact hu b

theorem controlled_of_inter {s t : G} (h : inter ρ ⁅s,t⁆ ≤ J.toSubmodule) :
    ⁅s,t⁆ ∈ controlled ρ J := by
  obtain ⟨u,hu⟩ := inner ρ s t
  refine ⟨u,h (show u.val ∈ inter ρ ⁅s,t⁆ from ?_),hu⟩
  intro b
  rw [hu,mul_assoc,Units.inv_mul,mul_one]

theorem inter_rank (h : inter ρ 1 ≤ J.toSubmodule) (s t : G) :
    finrank F (inter ρ ⁅s,t⁆) ≤ finrank F J := by
  obtain ⟨u,hu⟩ := inner ρ s t
  let V := inter ρ ⁅s,t⁆
  let f := (LinearMap.mulLeft F (u⁻¹).val).comp V.subtype
  have mem (x : V) : f x ∈ J := by
    apply h
    apply (inter_one ρ).mpr
    intro b
    change b * ((u⁻¹).val * x.val) = (u⁻¹).val * x.val * b
    have e := x.property b
    rw [hu] at e
    rw [mul_assoc (u⁻¹).val,← e,mul_assoc,← mul_assoc (u⁻¹).val,Units.inv_mul_cancel_left]
  have hf : Function.Injective (f.codRestrict J.toSubmodule mem) :=
    fun x y e => Subtype.ext ((u⁻¹).mul_right_inj.mp (congrArg Subtype.val e))
  exact LinearMap.finrank_le_finrank_of_injective hf

end GI.Auxiliary.SingleExponential.Operators.Escape
