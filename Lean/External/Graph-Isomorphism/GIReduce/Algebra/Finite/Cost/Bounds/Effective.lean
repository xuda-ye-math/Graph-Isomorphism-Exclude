module

public import GIReduce.Algebra.Finite.Cost.Bounds.Subspace

@[expose] public section

/-!
# A closed bound for the transporter's row programs

The numeric bound uses only the faithful permutation degree, point
list and generator lengths, dimension, characteristic and two input
row counts. The full ledger concerns elimination, operator generation
and materialized inspections. It does not count permutation operations,
the scalar preimage services, encoding or the cost of profiling.
-/

namespace GI.FiniteAlgebra

open Module Dispatch

universe u v w
namespace Dispatch.Cost

variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P]
    {N : Frame.{u,v} p P}

def reserve (P : Type w) [Fintype P] (w pts g r t h : ℕ) : Capacity P :=
  let b := Fintype.card P + (w + w^2 + pts + r + t)
  { b := b, degree := Nat.le_add_right _ _
    g := max g (Fintype.card P * Fintype.card P) + h * growth b }

theorem starts (N : Frame.{u,v} p P) (r t h : ℕ) :
    Fits (reserve P N.width N.points.length N.gens.length r t h) N h := by
  constructor
  · simp only [reserve]; omega
  · simp only [reserve]; omega
  · simp only [reserve,Nat.card_eq_fintype_card,le_refl]

variable [DecidableEq P]

def affineUnits (x : Affine N) :=
  (affineLedger x (starts N 0 0 (4*N.dimension+2))).charge

theorem affineUnits_bound (x : Affine N) :
    affineUnits x ≤ (N.dimension+1)^30 * (4*N.dimension+2) *
      localLimit p (reserve P N.width N.points.length N.gens.length 0 0 (4*N.dimension+2)) :=
  affineLedger_bound _ _

def input (x : Rows N) :=
  reserve P N.width N.points.length N.gens.length x.rs.length x.ts.length (height N.dimension)

omit [DecidableEq P] in
theorem small (x : Rows N) : SmallRows (input x) x := by
  constructor <;> simp only [input,reserve] <;> omega

def units (x : Rows N) :=
  (rowLedger x (starts N _ _ _) (small x)).charge

def polynomial (p : ℕ) (P : Type w) [Fintype P] (n w pts g r t : ℕ) :=
  leaves n * height n * localLimit p (reserve P w pts g r t (height n))

theorem units_bound (x : Rows N) :
    units x ≤ polynomial p P N.dimension N.width N.points.length N.gens.length
      x.rs.length x.ts.length :=
  rowLedger_bound _ _ _

end Dispatch.Cost

namespace Transport.LinearQuestion

variable {F : Type*} {H : Type u} {V : Type v} {P : Type w}
  [Field F] [Finite F] [Group H] [AddCommGroup V] [Module F V] [Fintype P]
  [DecidableEq H] [DecidableEq P] (q : LinearQuestion F H V P)
  {p e : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (b : Basis (Fin e) (ZMod p) F)

def rowUnits :=
  Cost.units (q.task (Coordinates.readBasis b) (Coordinates.readBasis q.basis))

omit [DecidableEq P] in
theorem initial_width :
    (q.frame (Coordinates.readBasis b) (Coordinates.readBasis q.basis)).width =
      e*q.dimension := by
  let : Module (ZMod p) V := Module.compHom V (algebraMap (ZMod p) F)
  let : IsScalarTower (ZMod p) F V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let d := Coordinates.readBasis b
  let a := Coordinates.readBasis q.basis
  change max (expanded d a).gens.length (expanded d a).tests.length = _
  rw [(expanded_lengths d a).1,(expanded_lengths d a).2,
    (Coordinates.readBasis_lengths b).1,(Coordinates.readBasis_lengths b).2,
    (Coordinates.readBasis_lengths q.basis).1,(Coordinates.readBasis_lengths q.basis).2,max_self,
    Nat.mul_comm]

theorem rowUnits_bound :
    let n := e*q.dimension
    q.rowUnits b ≤ Cost.polynomial p P n n q.points.length q.generators.length
      (q.source.length*e) (q.target.length*e) := by
  let d := Coordinates.readBasis b
  let a := Coordinates.readBasis q.basis
  have h := Cost.units_bound (q.task d a)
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
