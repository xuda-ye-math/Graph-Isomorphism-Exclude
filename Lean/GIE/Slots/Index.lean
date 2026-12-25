module

public import GITheory.Vector.Source.Transitive.Minimum
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
# The index in a simple quotient

Use the action of the cover on the vectors themselves. This avoids
choosing representatives of projective points.
-/

namespace GIE.Slots

open GI GI.Simple

variable {G X T : Type*} [Group G] [Group T] [Finite T] [IsSimpleGroup T]

theorem degree [Finite X] (f : G → X → X) (hi : Function.Injective f)
    (one : ∀ x, f 1 x = x) (mul : ∀ g h x, f (g*h) x = f g (f h x))
    (p : G →* T) (hp : Function.Surjective p) : minIndex T ≤ Nat.card X := by
  let perm (g : G) : Equiv.Perm X :=
    { toFun := f g
      invFun := f g⁻¹
      left_inv := fun x => by rw [← mul,inv_mul_cancel,one]
      right_inv := fun x => by rw [← mul,mul_inv_cancel,one] }
  let a : G →* Equiv.Perm X := MonoidHom.mk' perm (fun g h => Equiv.ext (mul g h))
  have ha : Function.Injective a :=
    fun _ _ h => hi (congrArg (fun e : Equiv.Perm X => ⇑e) h)
  exact minIndex_le_of_embedsSym ((IsSection.of_maps a ha p hp).embedsSym_perm le_rfl)

variable {F : Type*} [Field F] [Finite F]

theorem matrixDegree {I : Type*} [Fintype I] [DecidableEq I] (f : G →* Matrix I I F)
    (hi : Function.Injective f) (p : G →* T) (hp : Function.Surjective p) :
    minIndex T ≤ Nat.card F ^ Nat.card I := by
  rw [← Nat.card_fun]
  apply degree (fun g => (f g).mulVec) (Matrix.mulVec_injective.comp hi) _ _ p hp
  · intro x; rw [map_one,Matrix.one_mulVec]
  · intro g h x; rw [map_mul,Matrix.mulVec_mulVec]

omit [Finite F] in
theorem linearDegree {V : Type*} [AddCommGroup V] [Module F V] [Finite V]
    {H : Subgroup (V ≃ₗ[F] V)} (p : H →* T) (hp : Function.Surjective p) :
    minIndex T ≤ Nat.card V :=
  degree (fun g : H => ⇑g.val) (fun _ _ e => Subtype.ext (LinearEquiv.ext (congrFun e)))
    (fun _ => rfl) (fun _ _ _ => rfl) p hp

theorem alternDegree {n : ℕ} (e : T ≃* alternatingGroup (Fin n)) : minIndex T ≤ n := by
  apply minIndex_le_of_embedsSym
  exact ⟨(alternatingGroup (Fin n)).subtype.comp e.toMonoidHom,Subtype.val_injective.comp e.injective⟩

end GIE.Slots
