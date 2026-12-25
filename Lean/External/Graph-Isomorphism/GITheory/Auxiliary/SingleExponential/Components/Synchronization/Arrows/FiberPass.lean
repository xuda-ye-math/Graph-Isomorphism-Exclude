module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.FiberPassRow
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.FiberCovariant

@[expose] public section

/-!
# Source and target tests from an arbitrary starting label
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
    [IsSimpleRing (Corner i)] (fix : N ≤ fieldStab (vertex P R d).motion i)
    (r g t : G) (n : N) (eq : r*g = n.val*t)
    (pt : (vertex P R d).labels.act i t =
      (vertex P R d).labels.act ((vertex P R d).labels.act i r) g)
    (u : (Corner ((vertex P R d).labels.act i r))ˣ) (a : (Corner i)ˣ)
    (ha : SmallRoot.Pencil.Aligned (vertex P R d).motion (r := r) (g := g) rfl rfl pt u a)

include eq ha

private theorem through (V : G → Fin k → (Corner i)ˣ)
    (cv : ∀ w, T.evaluate B (V (n.val*t)) w =
      offsetMap (vertex P R d).motion (fix n.property).1 t
        (T.evaluate B (V t) ((T.turn B fix).act n w)))
    (atEntry : ∀ j, ∀ x : T.block B j,
      (((T.sources r j)⁻¹).val * x.val * (T.sources r j).val) =
        inner F ((vertex P R d).motion.mul (rfl : (vertex P R d).labels.act i r = _)
          (rfl : (vertex P R d).labels.act ((vertex P R d).labels.act i r) g = _) 1 u)
          (((V (r*g) j)⁻¹).val * x.val * (V (r*g) j).val)) :
    ∀ w, T.evaluate B (T.sources r) w * a.val =
      a.val * T.evaluate B (V t) ((T.turn B fix).act n w) := by
  intro w
  let v := (vertex P R d).motion.mul (rfl : (vertex P R d).labels.act i r = _)
    (rfl : (vertex P R d).labels.act ((vertex P R d).labels.act i r) g = _) 1 u
  have e : T.evaluate B (T.sources r) w = inner F v (T.evaluate B (V (r*g)) w) := by
    rw [T.evaluate_apply,T.evaluate_apply,map_add,map_sum]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => atEntry j (w.2 j))
    change w.1.val = v.val * w.1.val * (v⁻¹).val
    rw [← w.1.property.comm,mul_assoc,Units.mul_inv,mul_one]
  rw [eq,cv] at e
  have h := e.trans (aligned_offset (M := (vertex P R d).motion) _ _
    (fix n.property).1 pt eq u a ha _)
  rw [h]
  change a.val * _ * (a⁻¹).val * a.val = _
  rw [Units.inv_mul_cancel_right]

theorem source_pass
    (hu : ∀ j, eqUnit (F := F) (initialPath A.rules (T.center j) r) u ∈
      A.rules.S (A.action.act (T.z j) r) g) :
    ∀ w, T.evaluate B (T.sources r) w * a.val =
      a.val * T.evaluate B (T.sources t) ((T.turn B fix).act n w) := by
  have p : N ≤ (vertex P R d).labels.stabilizer i := fun _ hg => (fix hg).1
  apply T.through B fix r g t n eq pt u a ha T.sources
  · intro w
    rw [← T.moving_eq_turn B p fix n w]
    exact T.source_covariant B p n t w
  intro j z
  exact pass_at A.rules (T.center j) r g u _ z.val
    (source_conj A.rules (A.rules.mul (A.rules.base (T.z j) r) (hu j))
      (fun v hv => (T.of_block B j z v hv).symm))

theorem target_pass
    (hu : ∀ j, eqUnit (F := F) (initialPath A.rules (T.center j) r) u ∈
      A.rules.T (A.action.act (T.z j) r) g) :
    ∀ w, T.evaluate B (T.sources r) w * a.val =
      a.val * T.evaluate B (T.targets t) ((T.turn B fix).act n w) := by
  have p : N ≤ (vertex P R d).labels.stabilizer i := fun _ hg => (fix hg).1
  apply T.through B fix r g t n eq pt u a ha T.targets
  · intro w
    rw [← T.moving_eq_turn B p fix n w]
    exact T.target_covariant B p n t w
  intro j z
  exact pass_at A.rules (T.center j) r g u _ z.val
    (target_conj A.rules (A.rules.mul_target (A.rules.base (T.z j) r) (hu j))
      (fun v hv => (T.of_block B j z v hv).symm))

end Fiber

end GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
