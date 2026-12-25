module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Divide

@[expose] public section

/-!
# The three induction hypotheses

The regular, commuting and narrow calls have different dimension
allowances. They all decrease one common height and use the same
scalar or affine operation only within a local step.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow

open Solvable
open Solvable.Control (tag done narrowHeader accepts prepend short result gather)

open Derivation
open GI.FiniteAlgebra.Dispatch.Cost
open Solvable.Control (forward price bound room short_bound compressed)

open GI.FiniteAlgebra

theorem tag_length (F : Frame) (c : Capacity F.P) (j : ℕ) (hj : j ≤ 2) :
    (Codec.nat.put j).length ≤ (bound F c)^16 := by
  rw [Codec.nat_length]
  exact (by omega : j+1 ≤ 2+1).trans ((by decide : 2+1 ≤ 2^16).trans
    (Nat.pow_le_pow_left (Scale.two _ _ _) _))

abbrev engine (X : Job) (D : ℕ) := Dispatch.Rows.engine.{0,0,0} X.p X.P (Dispatch.effective X.p X.P) D

abbrev selector (X : Job) := Dispatch.effective.{0,0,0} X.p X.P

abbrev small (X : Job) (D k : ℕ) :=
  fun (N : Dispatch.Frame.{0,0,0} X.p X.P) (x : Dispatch.Rows N)
    (hn : 0 < N.dimension) (_ : N.dimension ≤ k) (hD : N.dimension ≤ D) =>
      (engine X D).positive (selector X) N x hn hD

def Regular (h : ℕ) : Prop :=
  ∀ (X : Job) (D : ℕ) (c : Capacity X.P) (hn : 0 < X.N.dimension)
    (hD : X.N.dimension ≤ D), Reserve X c h → 4*X.N.dimension+1 ≤ h →
    Ticket X c (price h (X.N.dimension^30)) (main X)
      ((engine X D).positive (selector X) X.N X.request hn hD).answer

def Commutative (h : ℕ) : Prop :=
  ∀ (X : Job) (D : ℕ) (c : Capacity X.P) (hn : 0 < X.N.dimension)
    (hD : X.N.dimension ≤ D) (ha : X.N.Abelian), Reserve X c h → X.N.dimension ≤ h →
    Ticket X c (price h X.N.dimension) (abelian X)
      ((engine X D).abelian (selector X) X.N X.request hn hD ha).answer

def Restricted (h : ℕ) : Prop :=
  ∀ (X : Job) (D : ℕ) (c : Capacity X.P) (hn : 0 < X.N.dimension)
    (hD : X.N.dimension ≤ D) (k : ℕ) (B : X.N.Family k),
    Reserve X c h → X.N.dimension+3*k+2 ≤ h →
    k ≤ bound X.toFrame c → FamilySize c B →
    Ticket X c (price h (X.N.dimension*k^29)) (narrow X k B)
      ((engine X D).narrow k (small X D k) X.N X.request hn hD B).answer

structure Level (h : ℕ) : Prop where
  regular : Regular h
  commutative : Commutative h
  restricted : Restricted h

namespace Level

theorem zero : Level 0 := by
  constructor
  · intro X D c hn hD fit ht
    omega
  · intro X D c hn hD ha fit ht
    omega
  · intro X D c hn hD k B fit ht
    omega

end Level

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow
