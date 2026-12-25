module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.PencilJob
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.FiberDispatch

@[expose] public section

/-!
# Cost of the operator comparison on one field-fixing branch

The space of all center-linear maps from the argument to the corner
has prime dimension equal to the native argument dimension times
the prime dimension of one corner. The coefficient algebras are the
effective actions on this space.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.Position.Batches GI.FiniteAlgebra Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic
open Double First.Quartic.Inflation BasisRAM Ideals Aggregate
open scoped GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Fiber
open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators

namespace RuleJob

theorem first_bound (j : RuleJob) :
    j.job.q.m * j.job.k ≤ (j.job.q.n * j.job.k) ^ 2 := by
  rw [pow_two,show j.job.k = 1 from rfl,Nat.mul_one,Nat.mul_one]
  exact Rectangle.range_size (actionOver (ZMod j.p) j.anchor.post) j.c j.v

theorem second_bound (j : RuleJob) :
    j.job.q.l * j.job.k ≤ (j.job.q.n * j.job.k) ^ 2 := by
  rw [pow_two,show j.job.k = 1 from rfl,Nat.mul_one,Nat.mul_one]
  exact Rectangle.range_size (actionOver (ZMod j.p) j.anchor.pre) j.opposite j.v

end RuleJob

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) {d : Hand} (A : q.DemandAt d)
    {i : (vertex q.P q.R d).Center} {N : Subgroup G} {k : ℕ} (T : Fiber A i N k)
    (l : List N) (τ : G) (fix : N ≤ fieldStab (vertex q.P q.R d).motion i)
    (hl : listGroup l = ⊤) (hk : 0 < k)
    (bound : k ≤ 2 ^ (9 * Fintype.card X + 1)) (B : Pencils A (Fintype.card X))

namespace Pencil

private theorem estimate {s k : ℕ} (b : k ≤ 2 ^ (9*s+1)) :
    1 + k * 2 ^ (8005*s+1) ≤ 2 ^ (batchExpD*s+batchExpD0) := by
  refine (Nat.add_le_add_left (Nat.mul_le_mul_right _ b) 1).trans ?_
  rw [← pow_add]
  let n := (9*s+1)+(8005*s+1)
  have hn : 0 < 2^n := by positivity
  have he : n+1 ≤ batchExpD*s+batchExpD0 := by
    unfold n batchExpD batchExpD0
    omega
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) he)
  rw [pow_succ]
  exact le_trans (Nat.add_le_add_right hn _) (le_of_eq (by rw [Nat.mul_two]))

include bound hk in
theorem charge :
    (input q A T l fix hl B (T.targets τ)).job.q.n *
      (input q A T l fix hl B (T.targets τ)).job.k ≤
        2 ^ (batchExpD * Fintype.card X + batchExpD0) * A.size := by
  rw [← Job.dimension_eq, RuleJob.dimension]
  have e := A.common (T.z ⟨0, hk⟩)
  rw [T.center, finrank_eq_card_basis (q.localBasis d i).2, Fintype.card_fin] at e
  exact Nat.mul_le_mul ((T.space_bound B).trans (estimate bound)) e.le

end Pencil

def pencilRequest :
    Request q N l (T.goals (.pencil B) τ) A.size :=
  let t := Pencil.input q A T l fix hl B (T.targets τ)
  { F := t.job.F
    extension := t.job.extension
    k := t.job.k
    e := t.job.e
    V := t.job.V
    A := t.job.A
    B := t.job.B
    input := t.job.q
    top := hl
    positive := t.job.positive
    solutions := Pencil.solutions q A T l fix hl B τ
    width := Pencil.charge q A T l τ fix hl hk bound B
    left := t.first_bound
    right := t.second_bound }

abbrev pencilProgram : PencilProgram := @pencilRequest

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows
