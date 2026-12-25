module

public import GIReduce.Algebra.Finite.Cost.Assembly.Policy
public import GIReduce.Algebra.Finite.Cost.Selector.Branch
public import GIReduce.Algebra.Finite.Cost.Selector.Labels
public import GIReduce.Algebra.Finite.Cost.Preimage.Effective

@[expose] public section

/-!
# Combined dialogue bound for the effective solver

The rate adds the selector, block systems, branches, final
translations, merging and compression to the row and preimage
services. This counts requests at the specified interfaces.
Representation, integer arithmetic and list handling need
additional costs in a bit implementation.
-/

namespace GI.FiniteAlgebra

open Module Dispatch

universe u v w
namespace Dispatch.Cost

variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P]
    {N : Frame.{u,v} p P}

def combinedLimit (p : ℕ) (c : Capacity P) :=
  let d := Fintype.card P
  let z := stageRate P
  ((phaseLimit p c + z * Fibers.stageLimit d c.b) +
    Selector.phase d c.b c.g z +
    Partition.phase d c.b c.g z) +
    ((bodyLimit c + Fibers.limit p d c.b c.g) + Assembly.limit p d c.b c.g)

def combinedBound (p : ℕ) (P : Type w) [Fintype P] (n w pts g r t : ℕ) :=
  leaves n * height n * combinedLimit p (reserve P w pts g r t (height n))

variable [DecidableEq P]

def combinedRates (p : ℕ) [Fact p.Prime] (c : Capacity P) : Rates.{u,v} p c :=
  (((serviceRates p c).add (Selector.rates p c)).add (Partition.rates p c)).add
    (Assembly.rates p c)

theorem combinedRates_total (p : ℕ) [Fact p.Prime] (c : Capacity P) :
    (combinedRates.{u,v} p c).total = combinedLimit p c := by
  simp only [combinedRates,Rates.total,Rates.add,serviceRates,Rates.rows,
    Fibers.rates,Selector.rates,Partition.rates,Assembly.rates,combinedLimit,Nat.add_zero]

def affineCombinedUnits (x : Affine N) :=
  (affineBy (combinedRates p _) x (starts N 0 0 (4*N.dimension+2))).charge

theorem affineCombinedUnits_bound (x : Affine N) :
    affineCombinedUnits x ≤ (N.dimension+1)^30 * (4*N.dimension+2) *
      combinedLimit p (reserve P N.width N.points.length N.gens.length 0 0 (4*N.dimension+2)) :=
  (affineBy (combinedRates p _) x (starts N 0 0 _)).charge_bound.trans
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (x.solve_work _)) (combinedRates_total _ _).le)

def combined (x : Rows N) :=
  (rowBy x (combinedRates p _) (starts N _ _ _) (small x)).charge

theorem combined_bound (x : Rows N) :
    combined x ≤ combinedBound p P N.dimension N.width N.points.length N.gens.length
      x.rs.length x.ts.length :=
  (rowBy x (combinedRates p _) (starts N _ _ _) (small x)).charge_bound.trans
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (x.solve_work _)) (combinedRates_total _ _).le)

end Dispatch.Cost

namespace Transport.LinearQuestion

variable {F : Type*} {H : Type u} {V : Type v} {P : Type w}
  [Field F] [Finite F] [Group H] [AddCommGroup V] [Module F V] [Fintype P]
  [DecidableEq H] [DecidableEq P] (q : LinearQuestion F H V P)
  {p e : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (b : Basis (Fin e) (ZMod p) F)

def combinedUnits :=
  Cost.combined (q.task (Coordinates.readBasis b) (Coordinates.readBasis q.basis))

theorem combinedUnits_bound :
    let n := e*q.dimension
    q.combinedUnits b ≤ Cost.combinedBound p P n n q.points.length q.generators.length
      (q.source.length*e) (q.target.length*e) := by
  let d := Coordinates.readBasis b
  let a := Coordinates.readBasis q.basis
  have h := Cost.combined_bound (q.task d a)
  have hs : (q.task d a).rs.length = q.source.length*e :=
    (expandRows_length d.gens q.source).trans
      (congrArg (q.source.length * ·) (Coordinates.readBasis_lengths b).1)
  have ht : (q.task d a).ts.length = q.target.length*e :=
    (expandRows_length d.gens q.target).trans
      (congrArg (q.target.length * ·) (Coordinates.readBasis_lengths b).1)
  rw [q.frame_dimension d a,q.initial_width b,hs,ht,finrank_eq_card_basis b,Fintype.card_fin] at h
  exact h

end Transport.LinearQuestion
end GI.FiniteAlgebra
