module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.FiberMoving
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.FiberShift

@[expose] public section

/-!
# Covariance of both operator evaluations under the center stabilizer
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components.Subfields
open Ideals Aggregate Module SmallRoot GI.FiniteAlgebra

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand} {s : ℕ}
    {A : Demand P R x y d} {i : (vertex P R d).Center} {N : Subgroup G} {k : ℕ}

namespace Fiber

variable (T : Fiber A i N k) (B : Pencils A s)

local notation "K" => Subalgebra.center F (Corner i)

variable (p : N ≤ (vertex P R d).labels.stabilizer i)

theorem moving_center (g : N) (τ : G) (t : T.Space B) :
    offsetMap (vertex P R d).motion (p g.property) τ (((T.moving B p).act g t).1.val) =
      t.1.val := by
  refine (offsetMap_center (vertex P R d).motion (p g.property) τ
    ((T.moving B p).act g t).1.property).trans ?_
  change ((fieldMotion p g * fieldMotion p g⁻¹) t.1).val = t.1.val
  rw [← map_mul,mul_inv_cancel,map_one]
  rfl

variable [IsSimpleRing (Corner i)]

private theorem covariant (g : N) (τ : G) (t : T.Space B)
    (V : ∀ z, G → (Corner (A.c z))ˣ) (hv : StableWitness A.rules V) :
    T.evaluate B (fun j => eqUnit (F := F) (T.center j) (V (T.z j) (g.val * τ))) t =
      offsetMap (vertex P R d).motion (p g.property) τ
        (T.evaluate B (fun j => eqUnit (F := F) (T.center j) (V (T.z j) τ))
          ((T.moving B p).act g t)) := by
  rw [T.evaluate_apply,T.evaluate_apply,map_add,T.moving_center B p g τ t,map_sum]
  apply congrArg (t.1.val + ·)
  refine Eq.trans ?_ (Equiv.sum_comp (T.action.actEquiv g) _)
  apply Finset.sum_congr rfl
  intro j _
  exact moveWitness A.rules V hv (T.center j) (T.center (T.action.act j g)) (T.move j g).symm
    (p g.property) τ _ _ (T.of_block B j (t.2 j)) (T.moving_link B p g t j)

theorem source_covariant (g : N) (τ : G) (t : T.Space B) :
    T.evaluate B (T.sources (g.val * τ)) t =
      offsetMap (vertex P R d).motion (p g.property) τ
        (T.evaluate B (T.sources τ) ((T.moving B p).act g t)) :=
  T.covariant B p g τ t _ (stable_source A.rules)

theorem target_covariant (g : N) (τ : G) (t : T.Space B) :
    T.evaluate B (T.targets (g.val * τ)) t =
      offsetMap (vertex P R d).motion (p g.property) τ
        (T.evaluate B (T.targets τ) ((T.moving B p).act g t)) :=
  T.covariant B p g τ t _ (stable_target A.rules)

end Fiber

end GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
