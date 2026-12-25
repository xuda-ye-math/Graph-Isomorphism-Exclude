module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.ListPair
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.FieldStab
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Lists

@[expose] public section

/-!
# Trivial field motion makes the transport linear

An element fixing a center and the center of its corner ring moves the center
space by a map linear over the center field. This map is a unit of the corner
ring, so it is absorbed by the unknown unit of the list test. The solutions
of the list test under the block permutation alone are therefore exactly the
simultaneous matches under the genuine semilinear transports.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot

open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

variable {F G I : Type} [Field F] [Group G] [Finite F] (B : CenterData F G I)

/-- Fixing the center of the corner ring fixes the center field. -/
theorem gamma_of_fixed {i : I} {g : G} (p : B.ρ.act i g = i)
    (h : ∀ r ∈ Subalgebra.center F (B.CornerRing i), B.motion.pull p r = r) (t : B.K i) :
    B.γ p t = t := by
  have : Nontrivial (B.P i) := Module.nontrivial_of_finrank_pos (R := B.K i) (B.pos i)
  obtain ⟨v, hv⟩ := exists_ne (0 : B.P i)
  let x : B.CornerRing i := op (t • LinearMap.id)
  have hx : x ∈ Subalgebra.center F (B.CornerRing i) := by
    rw [Subalgebra.mem_center_iff]
    intro b
    refine row_ext fun w => ?_
    rw [row_mul, row_mul]
    change t • b.unop w = b.unop (t • w)
    rw [map_smul]
  have fixed := congrArg (fun y : B.CornerRing i => B.lift p (y.unop v)) (h x hx)
  change B.lift p ((B.lift p).symm (t • B.lift p v)) = B.lift p (t • v) at fixed
  rw [(B.lift p).apply_symm_apply, (B.lift p).map_smul] at fixed
  have hne : B.lift p v ≠ 0 := fun e => hv ((B.lift p).injective (e.trans (B.lift p).map_zero.symm))
  exact (smul_left_injective (B.K i) hne fixed).symm

/-- The transport of a center space under trivial field motion. -/
def liftLinear {i : I} {g : G} (p : B.ρ.act i g = i) (h : ∀ t, B.γ p t = t) :
    B.P i ≃ₗ[B.K i] B.P i where
  toFun v := B.lift p v
  invFun v := (B.lift p).symm v
  map_add' := (B.lift p).map_add
  map_smul' t v := by
    change B.lift p (t • v) = t • B.lift p v
    rw [(B.lift p).map_smul]
    exact congrArg (· • B.lift p v) (h t)
  left_inv := (B.lift p).symm_apply_apply
  right_inv := (B.lift p).apply_symm_apply

/-- Under trivial field motion the pullback is an inner automorphism. -/
theorem pull_inner {i : I} {g : G} (p : B.ρ.act i g = i) (h : ∀ t, B.γ p t = t)
    (x : B.CornerRing i) :
    B.motion.pull p x =
      (rowUnit (liftLinear B p h)).val * x * ((rowUnit (liftLinear B p h))⁻¹).val :=
  rfl

/-- The represented transport is the action of one unit of the corner ring. -/
theorem eval_fixed {i : I} {g : G} (p : B.ρ.act i g = i) (h : ∀ t, B.γ p t = t)
    (a : (B.CornerRing i)ˣ) (v : B.P i) :
    B.eval p a v = (a * rowUnit (liftLinear B p h)).val.unop v := rfl

/-- Row endomorphisms act on the rows. -/
@[reducible] def rowModule (i : I) : Module (B.CornerRing i)ᵐᵒᵖ (B.P i) :=
  Module.compHom (B.P i)
    ((RingEquiv.opOp (Module.End (B.K i) (B.P i))).symm.toRingHom)

section Test

attribute [local instance] rowModule

theorem op_smul (i : I) (a : B.CornerRing i) (w : B.P i) : op a • w = a.unop w := rfl

instance rowTower (i : I) :
    @IsScalarTower F (B.CornerRing i)ᵐᵒᵖ (B.P i)
      (@MulOpposite.instSMul _ _ (@Algebra.toSMul F (B.CornerRing i) _ _ (B.cornerAlgebraF i)))
      _ _ :=
  @IsScalarTower.mk F (B.CornerRing i)ᵐᵒᵖ (B.P i)
    (@MulOpposite.instSMul _ _ (@Algebra.toSMul F (B.CornerRing i) _ _ (B.cornerAlgebraF i)))
    _ _ (fun f a w => algebraMap_smul (B.K i) f (a.unop.unop w))

instance rowComm (i : I) : SMulCommClass (B.CornerRing i)ᵐᵒᵖ F (B.P i) :=
  ⟨fun a f w => by
    change a.unop.unop (f • w) = f • a.unop.unop w
    rw [← algebraMap_smul (B.K i) f w, map_smul, algebraMap_smul]⟩

variable {J Z R : Type} [Group J] [AddCommGroup R] [Module F R] (σ : RightAction J Z)

/-- The list test under the block permutation alone decides the simultaneous matches under
the genuine transport of an element with trivial field motion. -/
theorem solutions_iff_eval {i : I} {g : G} (p : B.ρ.act i g = i) (hγ : ∀ t, B.γ p t = t)
    {L L' : Z → Submodule F (B.P i)} {v y : Rows F R (B.P i) Z}
    (hv : Rows.Presents v L) (hy : Rows.Presents y L') (h : J) :
    h ∈ (Rows.pair (A := B.CornerRing i) σ).solutions v y ↔
      ∃ a : (B.CornerRing i)ˣ, ∀ z w, w ∈ L (σ.act z h⁻¹) ↔ B.eval p a w ∈ L' z := by
  rw [Rows.solutions_iff hv hy]
  constructor
  · rintro ⟨a, m⟩
    refine ⟨a * (rowUnit (liftLinear B p hγ))⁻¹, fun z w => ?_⟩
    rw [eval_fixed B p hγ, inv_mul_cancel_right]
    exact m z w
  · rintro ⟨a, m⟩
    exact ⟨a * rowUnit (liftLinear B p hγ), fun z w => m z w⟩

end Test

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
