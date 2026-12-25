module

public import GIReduce.Abelian.Types.Ordinary.Lengths

@[expose] public section

/-!
# Structural charge for the principal reduction

The ordinary orbit assembly already includes chart and list costs.
The extra terms count checks on the original cover, invisible chart
generators, the scalar scans in the matrix algebra and the action
entries on the local rows. A unit is priced at the operation rate.
This is a structural estimate, separate from a machine realization
of each operation.
-/

namespace GI.Faithful.Ordinary.OrbitSolver.Counts

open GI.Bound GI.Tables

variable (l : Counts)

def linearUnits (n p : ℕ) :=
  l.units + (l.rows^4 * (l.cover^2 + 1)^3 +
    (l.rows * l.cover^2 * l.chart + (n^4 * p + n^3 * l.kernel * l.rows)))

def linearWidth (s p : ℕ) := max p (max (s^12) l.width)

def linearFee (s n p e : ℕ) := l.linearUnits n p * l.linearWidth s p ^ e

theorem linearUnits_bound (n p t : ℕ) (hl : l.width ≤ t) (hn : n ≤ t) (hp : p ≤ t) :
    l.linearUnits n p ≤ t^16 := by
  obtain ⟨ht,hc,_,hr,_,hk,hm⟩ := l.bounds
  have h₂ := ht.trans hl
  have h₁ := Size.one ((by decide : 1 ≤ 2).trans h₂)
  have h₃ := Size.plus h₂ (Nat.pow_le_pow_left (hc.trans hl) 2) h₁
  have h₄ := Size.mul (Nat.pow_le_pow_left (hr.trans hl) 4)
    ((Nat.pow_le_pow_left h₃ 3).trans_eq (pow_mul _ _ _).symm)
  have h₅ := Size.mul (Size.mul (Size.one (hr.trans hl))
    (Nat.pow_le_pow_left (hc.trans hl) 2)) (Size.one (hm.trans hl))
  have h₆ := Size.mul (Nat.pow_le_pow_left hn 4) (Size.one hp)
  have h₇ := Size.mul (Size.mul (Nat.pow_le_pow_left hn 3)
    (Size.one (hk.trans hl))) (Size.one (hr.trans hl))
  exact Size.plus h₂ (l.units_le.trans (Nat.pow_le_pow_left hl _))
    (Size.plus h₂ h₄ (Size.plus h₂ h₅ (Size.plus h₂ h₆ h₇)))

theorem linearFee_bound (s n p e : ℕ) (hs : 2 ≤ s) (hn : n ≤ s^6) :
    l.linearFee s n p e ≤ l.linearWidth s p ^ (16+e) := by
  exact Size.mul (l.linearUnits_bound n p _ ((le_max_right _ _).trans (le_max_right _ _))
    ((Size.up hs hn (by decide : 6 ≤ 12)).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (le_max_left _ _)) le_rfl

end GI.Faithful.Ordinary.OrbitSolver.Counts

namespace GI.Faithful.Ordinary.Elementary.LinearSolver

open GI.Bound GI.Tables

def width : Monomial := ⟨1,13*12⟩
def assembly (r : Rates) := Perfect.raise width (16+r.operation)
def work (r : Rates) := (assembly r).plus (Available.work r)
def equationWork (r : Rates) := (Monomial.mk 0 (3+r.operation)).plus (work r)
def calls (r : Rates) := Available.calls r

end GI.Faithful.Ordinary.Elementary.LinearSolver

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open GI.Vector.Affine.Frame.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)
    (hu : U.group ≤ F.kernel) (ha : ¬ q.topOnly F) (he : F.Exact)

open GI.Bound GI.Tables GI.FiniteAlgebra.Transport

def principalFee (r : Rates) :=
  (q.linearCounts F hu ha).linearFee (j.single hd).measure q.leaf.frame.dimension
    (B.characteristic U) r.operation

theorem principalFee_bound (r : Rates) :
    q.principalFee F hu ha r ≤ (LinearSolver.assembly r).eval (Scales.mk d).F j.measure := by
  have hs := (by decide : 2 ≤ 16).trans q.leaf.size.large
  rw [LinearSolver.assembly,Perfect.raise_eval]
  apply ((q.linearCounts F hu ha).linearFee_bound _ _ _ _ hs q.leaf.size.dimension).trans
  apply Nat.pow_le_pow_left
  rw [LinearSolver.width,Monomial.eval,pow_one]
  have hm : j.measure^(13*12) ≤ (Scales.mk d).F * j.measure^(13*12) :=
    Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos
  apply max_le
  · have hf : d ≤ (Scales.mk d).F :=
      (Nat.lt_pow_self (by decide : 1 < 2) (n := d)).le.trans (Scales.mk d).W_le_F
    exact (q.leaf.size.characteristic.trans hf).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos ((by decide : 1 ≤ 16).trans j.min_measure)))
  apply max_le
  · apply le_trans _ hm
    rw [pow_mul]
    exact Nat.pow_le_pow_left (j.single_size hd) _
  have hw := q.linear_count_bound F hu ha
  rw [Available.extent,Monomial.eval,pow_zero,one_mul] at hw
  exact hw.trans hm

end GI.Faithful.Ordinary.Elementary.Task
