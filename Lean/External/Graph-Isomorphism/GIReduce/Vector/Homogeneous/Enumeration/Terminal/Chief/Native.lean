module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Fiber
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Diagonal.Product
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Action.Plain

@[expose] public section

/-!
# Native interpretation of a componentwise projective agreement

A nonzero solution of the independent equations differs by a scalar
from the exact tensor product lift. Its fourth power acquires one
additional scalar common to all columns of the quotient.
-/

noncomputable section

namespace GI.Vector.Coordinates.Independent

open GI.FiniteAlgebra GI.Vector.Affine.Frame Module Equiv

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {F G H I : Type} [Field F] [Group G] [Group H]
    {U X : Type} [AddCommGroup U] [Module F U] [AddCommGroup X] [Module F X]
    {V W : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
    {π : G →* Perm I} {ρ : LinearRight F G U}
    [Fintype I] [DecidableEq I] [Module.Finite F U] [Nontrivial U] [∀ i, Module.Finite F (V i)]
    (r : Route π) (S : Decompose.System ρ π V)
    (q : ∀ i, FourthPower.Space F (V i) →ₗ[F] W i) (T : TensorMotion F W H) (w : H)
    (u : X ≃ₗ[F] X) (e : X ≃ₗ[F] U)
    (hu : ∀ x, e (u x) = r.operator S (e x))

include hu in
theorem Route.quotient_native
    (h : ∀ i, ∃ c : Fˣ, ∀ v, q i (S.motion.fourth.move (r.letter i) v i) =
      (c : F) • T.move w (fun j => q j (v j)) i) :
    let out := fun v => PiTensorProduct.map q (Decompose.Diagonal.order S (fourth F e v))
    ∃ c : Fˣ, ∀ v, out (fourth F u v) = (c : F) • T.operator w (out v) := by
  obtain ⟨c,hc⟩ := r.quotient_four S.motion rfl q T w h
  refine ⟨c,fun v => ?_⟩
  exact (congrArg (fun y => PiTensorProduct.map q (Decompose.Diagonal.order S y))
    (fourth_square e u (r.operator S) hu v)).trans <|
    (congrArg (PiTensorProduct.map q) (r.regroup S _)).trans (hc _)

theorem quotient_scale {Y : Type} [AddCommGroup Y] [Module F Y]
    (A B : X ≃ₗ[F] X) (q : FourthPower.Space F X →ₗ[F] Y)
    (T : Y ≃ₗ[F] Y) (he : ∃ a : Fˣ, ∀ v, A v = (a : F) • B v)
    (hq : ∃ c : Fˣ, ∀ v, q (fourth F B v) = (c : F) • T (q v)) :
    ∃ c : Fˣ, ∀ v, q (fourth F A v) = (c : F) • T (q v) := by
  obtain ⟨a,ha⟩ := he
  obtain ⟨c,hc⟩ := hq
  refine ⟨a ^ 4 * c, fun v => ?_⟩
  rw [Normalized.fourth_scale A B a ha v,map_smul,hc,Units.val_mul,mul_smul]

end GI.Vector.Coordinates.Independent

end
