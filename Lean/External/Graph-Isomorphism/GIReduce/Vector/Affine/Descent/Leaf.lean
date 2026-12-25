module

public import GIReduce.Vector.Affine.Assembly.Power
public import GIReduce.Vector.Affine.Descent.Solver
public import GIReduce.Vector.Affine.Principal

@[expose] public section

/-!
# Separating invariant cuts from irreducible linear transport

The affine branch requires two remaining algorithms. One finds a
proper cut or certifies simplicity. The other transports an ordinary
vector in a simple module, with the original permutation cover.
The nonprincipal branch makes neither of these calls recursively.
-/

noncomputable section

namespace GI.Vector.Affine

open GI.Faithful GI.Faithful.Inflated GI.FiniteAlgebra Transport GI.Tables

variable {p d k s a b c e : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d}

structure Selector (d k : ℕ) where
  run {p s : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : Frame.{0,0} p P d) (h : N.Envelope k s) (hn : 0 < N.dimension) : Decision N × ℕ

def Selector.Priced (D : Selector d k) (e : ℕ) : Prop :=
  ∀ {p s : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : Frame.{0,0} p P d) (h : N.Envelope k s) (hn : 0 < N.dimension),
    (D.run N h hn).2 ≤ projectedCap d s ^ e

structure LinearAnswer (N : Frame.{0,0} p P d) (v u : N.V) where
  answer : Option (GeneratorCoset N.G)
  exact : answers answer = {g | N.action.act g v = u}
  charge : ℕ

structure LinearSolver (d k : ℕ) where
  run {p s : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : Frame.{0,0} p P d) (h : N.Envelope k s) (hn : 0 < N.dimension)
    (hs : N.action.Simple) (v u : N.V) : LinearAnswer N v u

def LinearSolver.Priced (A : LinearSolver d k) (b : ℕ) : Prop :=
  ∀ {p s : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : Frame.{0,0} p P d) (h : N.Envelope k s) (hn : 0 < N.dimension)
    (hs : N.action.Simple) (v u : N.V), (A.run N h hn hs v u).charge ≤ projectedCap d s ^ b

variable (E : Short.Engine) (H : Simple.ExceptionalAut.{0} d a)
  (D : Selector d k) (A : LinearSolver d k)

def simple (x : Job N) (h : N.Envelope k s) (hn : 0 < N.dimension)
    (hs : N.action.Simple) : x.Reply × ℕ :=
  match he : x.origin with
  | some v =>
    let l := A.run N h hn hs v (x.target + v)
    (x.finish l.answer (l.exact.trans (x.linear_fiber he).symm), 1 + l.charge)
  | none =>
    let y := x.nonprincipal E H hs (x.origin_none he)
    (y.1,1 + y.2.total)

def procedures : Procedures d k where
  select := D.run
  simple := simple E H A

def leafPower (a k c b : ℕ) := max 1 (max b (2 * Job.branchExponent a k c)) + 1

theorem simple_priced (hc : E.algorithm.Priced c) (ha : A.Priced b) (x : Job N)
    (h : N.Envelope k s) (hn : 0 < N.dimension) (hs : N.action.Simple) :
    (simple E H A x h hn hs).2 ≤ projectedCap d s ^ leafPower a k c b := by
  have hx : 2 ≤ projectedCap d s := (by decide : 2 ≤ 16).trans
    (h.large.trans (Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos))
  have hl : 1 ≤ projectedCap d s := by omega
  rw [simple]
  split
  next v _ =>
    exact Size.plus hx (Size.one hl)
      (Size.up hx (ha N h hn hs v (x.target+v)) (le_max_left _ _))
  next he =>
    have hv := x.nonprincipal_power E H hs (x.origin_none he) hc h.fits
    have ht : projectedCap d (s^2) ≤ projectedCap d s ^ 2 := by
      rw [projectedCap,projectedCap,mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
    have hb := hv.trans (Nat.pow_le_pow_left ht _)
    rw [← pow_mul] at hb
    exact Size.plus hx (Size.one hl) (Size.up hx hb (le_max_right _ _))

theorem solver_priced (hc : E.algorithm.Priced c) (hD : D.Priced e) (ha : A.Priced b) :
    (procedures E H D A).solver.Priced (7 + max e (leafPower a k c b)) := by
  apply Procedures.priced
  intro t
  constructor
  · intro _ _ _ _ _ M h hn
    exact (hD M h hn).trans (Nat.pow_le_pow_right
      (Nat.mul_pos (Scales.mk d).F_pos ((by decide : 0 < 16).trans_le h.large)) (le_max_left _ _))
  · intro _ _ _ _ _ M x h hn hs
    exact (simple_priced E H A hc ha x h hn hs).trans (Nat.pow_le_pow_right
      (Nat.mul_pos (Scales.mk d).F_pos ((by decide : 0 < 16).trans_le h.large)) (le_max_right _ _))

end GI.Vector.Affine
