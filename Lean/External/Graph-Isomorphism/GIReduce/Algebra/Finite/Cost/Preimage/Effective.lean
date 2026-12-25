module

public import GIReduce.Algebra.Finite.Cost.Preimage.Policy
public import GIReduce.Algebra.Finite.Cost.Bounds.Effective

@[expose] public section

/-!
# Combined charge for row programs and preimage dialogues

The rate includes the normal closure of successful scalar preimages,
all paired additive sifts, affine corrections, and character-kernel
chains at the visited selector stages. Other cover computations,
integer arithmetic, encoding and the cost of profiling are separate.
-/

namespace GI.FiniteAlgebra

open Module Dispatch

universe u v w
namespace Dispatch.Cost

variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P]
    {N : Frame.{u,v} p P}

def serviceLimit (p : ℕ) (c : Capacity P) :=
  (phaseLimit p c + stageRate P * Fibers.stageLimit (Fintype.card P) c.b) +
    (bodyLimit c + Fibers.limit p (Fintype.card P) c.b c.g)

def serviceBound (p : ℕ) (P : Type w) [Fintype P] (n w pts g r t : ℕ) :=
  leaves n * height n * serviceLimit p (reserve P w pts g r t (height n))

variable [DecidableEq P]

def serviceRates (p : ℕ) [Fact p.Prime] (c : Capacity P) : Rates.{u,v} p c :=
  (Rates.rows p c).add (Fibers.rates p c)

def affineServiceUnits (x : Affine N) :=
  (affineBy (serviceRates p _) x (starts N 0 0 (4*N.dimension+2))).charge

theorem affineServiceUnits_bound (x : Affine N) :
    affineServiceUnits x ≤ (N.dimension+1)^30 * (4*N.dimension+2) *
      serviceLimit p (reserve P N.width N.points.length N.gens.length 0 0 (4*N.dimension+2)) :=
  (affineBy (serviceRates p _) x (starts N 0 0 _)).charge_bound.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (x.solve_work _)))

def services (x : Rows N) :=
  (rowBy x (serviceRates p _) (starts N _ _ _) (small x)).charge

theorem services_bound (x : Rows N) :
    services x ≤ serviceBound p P N.dimension N.width N.points.length N.gens.length
      x.rs.length x.ts.length :=
  (rowBy x (serviceRates p _) (starts N _ _ _) (small x)).charge_bound.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (x.solve_work _)))

end Dispatch.Cost

namespace Transport.LinearQuestion

variable {F : Type*} {H : Type u} {V : Type v} {P : Type w}
  [Field F] [Finite F] [Group H] [AddCommGroup V] [Module F V] [Fintype P]
  [DecidableEq H] [DecidableEq P] (q : LinearQuestion F H V P)
  {p e : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (b : Basis (Fin e) (ZMod p) F)

def serviceUnits :=
  Cost.services (q.task (Coordinates.readBasis b) (Coordinates.readBasis q.basis))

theorem serviceUnits_bound :
    let n := e*q.dimension
    q.serviceUnits b ≤ Cost.serviceBound p P n n q.points.length q.generators.length
      (q.source.length*e) (q.target.length*e) := by
  let d := Coordinates.readBasis b
  let a := Coordinates.readBasis q.basis
  have h := Cost.services_bound (q.task d a)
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
