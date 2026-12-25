module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Pencils
public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.ChildBound

@[expose] public section

/-!
# Size estimates for the moving pencil

The derived deck has at most 2^(2s) occurrences per center.
The evaluation domain has one scalar coordinate and at most
2^(8005s+1) coordinates per original child.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open GI.Auxiliary.SingleExponential.Operators

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

open Ideals Aggregate Double.Site Double.Site.Prepared
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

namespace Part
open Adaptive First.Quartic.Inflation Affine.Mixed
open GI.FiniteAlgebra.Dispatch GI.FiniteAlgebra.Transport

open GI.Auxiliary.Normalization GI.Position.BudgetTest


namespace SemisimpleCase

private theorem width_bound {C s n m : ℕ} (hs : 0 < s) (hn : n ≤ 2 ^ ((2*C+2)*s))
    (hm : m ≤ 1 + n * 2 ^ (8005*s+1)) : m ≤ 2 ^ ((2*C+8015)*s) := by
  let k := (2*C+2)*s + (8005*s+1)
  have h : n * 2 ^ (8005*s+1) ≤ 2 ^ k :=
    (Nat.mul_le_mul_right _ hn).trans_eq (pow_add 2 _ _).symm
  calc
    _ ≤ 2 ^ k + 2 ^ k := hm.trans (Nat.add_le_add (Nat.one_le_pow _ _ (by decide)) h)
    _ = 2 ^ (k+1) := by rw [pow_succ,mul_two]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold k; rw [add_mul,add_mul]; omega)

variable {C : ℕ} {w : Site} {r : Hand} (x : SemisimpleCase C w r)

include x in
theorem hs : 0 < w.j.degree := by
  have h : x.S.deck.size < 2 ^ (C * w.j.degree) := x.S.small
  by_contra! bad
  rw [Nat.eq_zero_of_le_zero bad,mul_zero,pow_zero] at h
  exact (Nat.not_lt_of_le (Nat.zero_lt_of_lt (Tree.deckBase x.S.deck).isLt)) h

include x in
theorem hu {u : ℕ} (h : u ≤ 2 ^ (2*w.j.degree) * x.E.n) :
    u ≤ 2 ^ ((2*C+4)*w.j.degree) := by
  have e : x.E.n ≤ 2 ^ ((2*C+2)*w.j.degree) := x.count.trans x.S.child_bound
  refine (h.trans (Nat.mul_le_mul_left _ e)).trans_eq ?_
  rw [← pow_add]
  congr 1
  ring

include x in
theorem hn {n m : ℕ} (h : n = m * x.E.size)
    (hm : m ≤ 1 + x.E.n * 2 ^ (8005*w.j.degree+1)) :
    n ≤ 2 ^ ((2*C+8015)*w.j.degree) * allowance w := by
  rw [h]
  exact Nat.mul_le_mul (width_bound x.hs (x.count.trans x.S.child_bound) hm)
    (x.size.le.trans x.b)

end SemisimpleCase

end Part

end GI.RAM.Auxiliary.SingleExponential.Components
