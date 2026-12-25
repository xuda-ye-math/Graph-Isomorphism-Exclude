module

public import GIReduce.Algebra.Finite.Cost.Transition.Power

@[expose] public section

/-!
# Expanded operation allowances for the complete recursion

The bounds apply on the original group and its potentially
nonsolvable kernel. Only the linear image needs to be solvable.
-/

namespace GI.FiniteAlgebra

open Dispatch Module

set_option exponentiation.threshold 8192

namespace Dispatch.Cost.Transition

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] [DecidableEq P]
    {N : Frame.{u,v} p P}

def affine (x : Affine N) :=
  weighted (affineCombinedUnits x) (affineUnits x)
    (reserve P N.width N.points.length N.gens.length 0 0 (4*N.dimension+2))

def rows (x : Rows N) := weighted (combined x) (rowUnits x) (Cost.input x)

theorem affine_bound (x : Affine N) {A : ℕ} (ha : 16 ≤ A) (hp : p ≤ A)
    (hd : Fintype.card P ≤ A) (hw : N.width ≤ A) (ht : N.points.length ≤ A)
    (hg : N.gens.length ≤ A) : affine x ≤ A^2055 :=
  (weighted_le (affineCombinedUnits_bound x) (affineUnits_bound x)).trans
    (affine_power ha hp hd (N.dimension_width.trans hw) hw ht hg)

theorem rows_bound (x : Rows N) {A : ℕ} (ha : 16 ≤ A) (hp : p ≤ A)
    (hd : Fintype.card P ≤ A) (hw : N.width ≤ A) (ht : N.points.length ≤ A)
    (hg : N.gens.length ≤ A) (hr : x.rs.length ≤ A) (hs : x.ts.length ≤ A) :
    rows x ≤ A^2266 :=
  (weighted_le (p := p) (c := Cost.input x) (u := leaves N.dimension * height N.dimension)
    (combined_bound x) (rowUnits_bound x)).trans
      (rows_power ha hp hd (N.dimension_width.trans hw) hw ht hg hr hs)

end Dispatch.Cost.Transition

namespace Transport.LinearQuestion

variable {F H V P : Type*} [Field F] [Finite F] [Group H] [AddCommGroup V] [Module F V]
    [Fintype P] [DecidableEq H] [DecidableEq P] (q : LinearQuestion F H V P)
    {p e : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (b : Basis (Fin e) (ZMod p) F)

def expandedUnits :=
  Cost.Transition.rows (q.task (Coordinates.readBasis b) (Coordinates.readBasis q.basis))

theorem expandedUnits_power {A : ℕ} (ha : 16 ≤ A) (hp : p ≤ A) (he : e ≤ A)
    (hd : Fintype.card P ≤ A) (hn : q.dimension ≤ A)
    (hl : q.points.length ≤ A) (hg : q.generators.length ≤ A)
    (hr : q.source.length ≤ A) (ht : q.target.length ≤ A) :
    q.expandedUnits b ≤ A^4532 := by
  let d := Coordinates.readBasis b
  let a := Coordinates.readBasis q.basis
  have ha' : A ≤ A * A := Nat.le_mul_of_pos_right _ ((by decide : 0 < 16).trans_le ha)
  have hw : (q.frame d a).width ≤ A*A := (q.initial_width b).le.trans (Nat.mul_le_mul he hn)
  have hs : (q.task d a).rs.length = q.source.length*e :=
    (expandRows_length d.gens q.source).trans
      (congrArg (q.source.length * ·) (Coordinates.readBasis_lengths b).1)
  have hu : (q.task d a).ts.length = q.target.length*e :=
    (expandRows_length d.gens q.target).trans
      (congrArg (q.target.length * ·) (Coordinates.readBasis_lengths b).1)
  have h := Cost.Transition.rows_bound (q.task d a) (ha.trans ha') (hp.trans ha')
    (hd.trans ha') hw (hl.trans ha') (hg.trans ha')
    (hs.le.trans (Nat.mul_le_mul hr he)) (hu.le.trans (Nat.mul_le_mul ht he))
  rw [← pow_two,← pow_mul] at h
  exact h

end Transport.LinearQuestion
end GI.FiniteAlgebra
