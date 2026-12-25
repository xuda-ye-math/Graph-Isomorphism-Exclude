module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Finish
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Tables

@[expose] public section

/-!
# Charging one failed test

At most n source rows use a common transversal of size at most
2^(4s) n⁴. Each smaller job has prime dimension n² times a corner
dimension. The same exponent covers both estimates.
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

variable {w : Site} {r : Hand} {a : Part w}

namespace IdealBatch

variable (x : IdealBatch a r)

variable {c C : ℕ}

structure Price (c : ℕ) : Prop where
  positive : 0 < w.j.degree
  count : x.D.size * x.tails.length ≤ 2 ^ (c * w.j.degree)
  small : x.A.n * (x.A.n * x.A.size) ≤ 2 ^ (c * w.j.degree) * w.j.dimension

private theorem count_aux {n s : ℕ} (hc : 10*C+14 ≤ c)
    (hn : n ≤ 2 ^ ((2*C+2)*s)) : n * Cuts.cap s n ≤ 2 ^ (c*s) := by
  calc
    _ = 2 ^ (4*s) * n^5 := by
      unfold Cuts.cap
      rw [show 4*s = 2*s*2 by ring,pow_mul 2 (2*s) 2]
      ring
    _ ≤ 2 ^ (4*s) * (2 ^ ((2*C+2)*s))^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)
    _ = 2 ^ ((10*C+14)*s) := by rw [← pow_mul,← pow_add]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hc)

private theorem small_aux {n s m M : ℕ} (hc : 10*C+14 ≤ c)
    (hn : n ≤ 2 ^ ((2*C+2)*s)) (hm : m ≤ M) : n * (n*m) ≤ 2 ^ (c*s)*M := by
  rw [← mul_assoc]
  refine Nat.mul_le_mul ((Nat.mul_le_mul hn hn).trans ?_) hm
  rw [← pow_add,← add_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))

theorem price (hc : 10*C+14 ≤ c) (hs : 0 < w.j.degree)
    (hn : x.A.n ≤ 2 ^ ((2*C+2)*w.j.degree)) (hm : x.A.size ≤ allowance w) : x.Price c :=
  ⟨hs,(Nat.mul_le_mul x.size x.length).trans (count_aux hc hn),
    small_aux hc hn (hm.trans (Nat.sub_le _ _))⟩

variable (h : x.Price c)

def requests : FreshRequests w c where
  positive := h.positive
  n := x.D.size * x.tails.length
  count := h.count
  job k := (x.input (x.position k).1 (x.position k).2).job
  smaller k := by rw [x.degree]; exact x.less
  small k := by rw [x.dimension]; exact h.small
  compact k := by
    rw [IdealJob.env]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

def board : FreshBoard a c := ⟨x.requests h,x.finish⟩

end IdealBatch

end Part

end GI.RAM.Auxiliary.SingleExponential.Components
