module

public import GIReduce.Vector.Affine.Frame
public import GIReduce.Bound.Small.Unlisted

@[expose] public section

/-!
# Affine transport interface for small logarithmic sections

The vector space is represented by coordinates of polynomial length.
Its order can exceed the cost bound. The composition bound is on the
linear image, and the characteristic is bounded by value.
-/

namespace GI.Faithful.Inflated

open GI.Vector.Affine

variable {d k p : ℕ} [Fact p.Prime] {P : Type} [Fintype P]

def AffineInput (N : Frame.{0,0,0} p P d) (k size : ℕ) : Prop :=
  16 ≤ size ∧ p ≤ d ∧ Nat.card N.V ≤ 2^((d+2+Nat.clog 2 size)^k) ∧
  Fintype.card P ≤ size^6 ∧ N.width ≤ size^6 ∧ N.points.length ≤ size^6 ∧
  N.gens.length ≤ size^6

structure AffineSolver (d k : ℕ) where
  run (size : ℕ) {p : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0,0} p P d} (x : Job N) (h : AffineInput N k size) : x.Reply × ℕ

def AffineSolver.Priced (L : AffineSolver d k) (a : ℕ) : Prop :=
  ∀ (size : ℕ) {p : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0,0} p P d} (x : Job N) (h : AffineInput N k size),
    (L.run size x h).2 ≤ (projectedCap d size)^a

end GI.Faithful.Inflated
