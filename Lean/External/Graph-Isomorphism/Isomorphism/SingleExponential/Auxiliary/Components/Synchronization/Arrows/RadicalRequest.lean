module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Radical
public import GIMachine.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Request
public import GIMachine.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.IdealJob
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Choose

@[expose] public section

/-!
# The radical request on a fixed parent

The diagonal ideal comparison uses the original alphabet, its induced
permutation on the ordered fiber, and two displayed idempotents per
child. Its dimension over the prime field is the corner dimension
times the square of the number of children.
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

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) {d : Hand} (A : q.DemandAt d)
    {i : (vertex q.P q.R d).Center} {N : Subgroup G} {k : ℕ} (T : Fiber A i N k)
    (l : List N) (τ : G) (fix : N ≤ fieldStab (vertex q.P q.R d).motion i)
    (hl : listGroup l = ⊤) (hk : 0 < k)
    (bound : k ≤ 2 ^ (9 * Fintype.card X + 1))
    (nonzero : Ring.jacobson (A.rules.K A.first) ≠ ⊥)
    (proper : ∀ z, radicalAlgebra (A.rules.K z) ≠ ⊤)

namespace Radical

def input : IdealJob where
  p := p
  G := N
  X := X
  D := q.D
  π := q.π.comp N.subtype
  inj := q.inj.comp N.subtype_injective
  l := l
  top := hl
  C := Corner i
  m := (q.localBasis d i).1
  positive := by
    have e := Module.finrank_pos (R := ZMod p) (M := Corner i)
    rw [finrank_eq_card_basis (q.localBasis d i).2, Fintype.card_fin] at e
    exact e
  b := (q.localBasis d i).2
  k := k
  nonempty := hk
  ρ := T.action
  x j := IdealRows.generator (q.localBasis d i).2 (T.radicalFrom j)
  y j :=
    let v := offset A.rules (T.center j) τ
    (v⁻¹).val * IdealRows.generator (q.localBasis d i).2 (T.radicalFrom j) * v.val

omit [DecidableEq G] in
include hk T in
theorem width : (q.localBasis d i).1 = A.size := by
  have e := A.common (T.z ⟨0,hk⟩)
  rw [T.center, finrank_eq_card_basis (q.localBasis d i).2, Fintype.card_fin] at e
  exact e

omit [DecidableEq G] in
include bound hk T in
theorem charge :
    k * (k * (q.localBasis d i).1) * 1 ≤
      2 ^ (batchExpD * Fintype.card X + batchExpD0) * A.size := by
  rw [width q A T hk, mul_one, ← mul_assoc]
  apply Nat.mul_le_mul_right
  refine (Nat.mul_le_mul bound bound).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold batchExpD batchExpD0
  omega

include fix nonzero proper in
theorem solutions :
    (input q A T l τ hl hk).job.q.solutions =
      T.goals (.radical (s := Fintype.card X) nonzero proper) τ := by
  let := q.semisimple d
  ext g
  refine Iff.trans ?_ (T.radical_iff τ fix nonzero proper g).symm
  exact (input q A T l τ hl hk).solutions
    (I := T.radicalFrom) (J := T.radicalTo τ)
    (fun j => IdealRows.presents (q.localBasis d i).2 (T.radicalFrom j))
    (fun j => IdealRows.conjugate (T.radicalFrom j)
      (IdealRows.presents (q.localBasis d i).2 (T.radicalFrom j))
      (offset A.rules (T.center j) τ)) g

end Radical

def radicalRequest :
    Request q N l (T.goals (.radical (s := Fintype.card X) nonzero proper) τ) A.size :=
  let t := Radical.input q A T l τ hl hk
  { F := t.job.F
    extension := t.job.extension
    k := t.job.k
    e := t.job.e
    V := t.job.V
    A := t.job.A
    B := t.job.B
    input := t.job.q
    top := hl
    positive := t.pos
    solutions := Radical.solutions q A T l τ fix hl hk nonzero proper
    width := Radical.charge q A T hk bound
    left := by
      change t.m * 1 ≤ (t.d * 1) ^ 2
      rw [Nat.mul_one, Nat.mul_one]
      exact le_trans (le_trans (Nat.le_mul_of_pos_left _ t.nonempty)
        (Nat.le_mul_of_pos_left _ t.nonempty)) (Nat.le_self_pow (by decide : 2 ≠ 0) t.d)
    right := by
      change t.d * 1 ≤ (t.d * 1) ^ 2
      exact Nat.le_self_pow (by decide) _ }

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows
