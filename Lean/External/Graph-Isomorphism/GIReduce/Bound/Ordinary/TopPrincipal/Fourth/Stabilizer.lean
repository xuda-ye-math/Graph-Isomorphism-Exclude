module

public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Traversal
public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.ReachedAdapter

@[expose] public section

/-!
# Passing from stabilizer plans to the reached homogeneous service

Only label stabilizers on the actual final restriction require
coordinate solvers. The transversal work is absorbed by a fixed
polynomial with no dependence on the parameter exponent.
-/

namespace GI.Faithful.Ordinary.TopPrincipal.Fourth

open GI.Bound GI.Tables GI.Vector.Affine.Frame.Coordinate

variable {d p : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {j : Internal d} {hd : 5 ≤ d}
    (hz : N.Bounds (j.single hd).measure) (hm : N.dimension ≤ j.measure^2)
    (C : Chart N)

def lifted (u : Monomial) := u.plus ⟨0,1113⟩

set_option exponentiation.threshold 1536 in
include hz hm in
theorem allowance_le : C.allowance ≤ j.measure^1113 := by
  have h₂ := (by decide : 2 ≤ 16).trans j.min_measure
  have h₁ := Size.one ((by decide : 1 ≤ 2).trans h₂)
  have ng := hz.gens.trans ((Nat.pow_le_pow_left (j.single_size hd) 12).trans_eq
    (pow_mul _ 13 12).symm)
  have np := hz.degree.trans ((Nat.pow_le_pow_left (j.single_size hd) 6).trans_eq
    (pow_mul _ 13 6).symm)
  have nc := C.small.trans ((Nat.pow_le_pow_left hm 132).trans_eq (pow_mul _ 2 132).symm)
  have nw := Size.mul nc (Size.plus h₂ h₁ (Size.mul (Size.one h₂) ng))
  have nt := Size.mul (Size.one h₂) (Size.mul nc (Size.plus h₂ nw (Size.mul nw nw)))
  have ns := Size.mul nw (Size.plus h₂ nc h₁)
  have nl := Size.plus h₂ (Size.mul np np) h₁
  rw [← sq] at nl
  exact Size.plus h₂ (Size.plus h₂ (Size.plus h₂ nt nc) ns) nl

set_option exponentiation.threshold 1536 in
include hz hm in
theorem lifted_le (u : Monomial) :
    u.eval (Scales.mk d).F j.measure + C.allowance ≤
      (lifted u).eval (Scales.mk d).F j.measure := by
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans j.min_measure))
  apply Nat.add_le_add le_rfl
  rw [Monomial.eval,pow_zero,one_mul]
  exact allowance_le hz hm C

end GI.Faithful.Ordinary.TopPrincipal.Fourth

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Completion.Ticket

open GI.Bound GI.Tables GI.Vector.Affine.Frame.Coordinate TopPrincipal
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d a k R : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Ordinary.Frame j}
    {u : Monomial} {aut : Simple.ExceptionalAut.{0} d a}

abbrev Stabilizers (F : Frame j) (hd : 5 ≤ d) (k : ℕ)
    (aut : Simple.ExceptionalAut.{0} d a) (R : ℕ) (u : Monomial) :=
  ∀ (x : Call F hd k) (t : Top x) (hn : 0 < t.frame.dimension),
    Chart.Plan (lastChain aut R x t hn).last.child (u.eval (Scales.mk d).F j.measure)

def fromStabilizers (A : Stabilizers F hd k aut R u) :
    ReachedPlans F hd k aut R (Fourth.lifted u) :=
  fun x t hn =>
    let C := (lastChain aut R x t hn).last
    let h := x.request.task.top_input F t x.request.large
    let L := A x t hn
    L.engine (Fourth.lifted_le (C.bounds h.1) (child_dimension x t C) L.chart u)

end GI.Faithful.Ordinary.Elementary.Completion.Ticket
