module

public import Isomorphism.SingleExponential.Ordinary.Timing
public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Inputs
public import Isomorphism.First.Quartic.First.Linear.Jobs.Transport.Bounds
public import Isomorphism.First.Quartic.Ordinary.Residual.Credit

@[expose] public section

/-!
# Paying for the vector gate out of the ordinary invocation

The displayed exponent depends only on the installed rules. The path
bounds the support and top permutation degrees as well as the mass.
The input bounds supply the remaining lengths, including the root list.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.Visible

open GI.Bound GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Vector.Homogeneous

def vectorPower (t : Raised.Plan) (e : ℕ) :=
  1 + (Mixed.power e).param + (Mixed.power e).size +
    ((OrbitSolver.domain t).param + (OrbitSolver.domain t).size) * 39 * 12

variable {d e k n : ℕ} {hd : 5 ≤ d} {t : Raised.Plan}
    {U : Installation t e hd k}

private theorem grow (n : ℕ) (t : Raised.Plan) (e : ℕ) :
    n ≤ n ^ vectorPower t e :=
  Nat.le_self_pow (by unfold vectorPower; omega) _

set_option exponentiation.threshold 1024 in
private theorem frame (a : Invocation U) (h : a.credit ≤ n) :
    vectorSize t a.j ^ 12 ≤ n ^ vectorPower t e := by
  have hp := a.two h
  unfold vectorSize
  refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left
    ((OrbitSolver.domain t).monotone (a.param_bound h) (a.measure_bound h)) 39) 12).trans ?_
  rw [Monomial.eval,← Nat.pow_add,← Nat.pow_mul,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by unfold vectorPower; omega)

private theorem reach (a : Invocation U) (h : a.credit ≤ n) {s : Mixed.State}
    (hu : Mixed.Reached a.R e s) : s.cost (Mixed.factor d e) ≤ n ^ vectorPower t e := by
  have hp := a.two h
  apply (hu.full_cost U.S.models U.S.estimates).trans
  apply ((Mixed.power e).monotone (a.param_bound h) (a.measure_bound h)).trans
  rw [Monomial.eval,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by omega) (by unfold vectorPower; omega)

theorem fits (a : Invocation U) (h : a.credit ≤ n)
    {p u w v : ℕ} [Fact p.Prime] {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (N : GI.Vector.Affine.Frame.{0,0} p Ω d) (A : Relative N u w v)
    (hn : N.Bounds (vectorSize t a.j)) (hr : A.roots.length ≤ (vectorSize t a.j)^12)
    (path : Mixed.Reached a.R e A.profile) (x y : N.V) :
    Jobs.Transport.Fits (Jobs.Transport.Query.ofVector N A a.j.measure x y)
      (n ^ vectorPower t e) := by
  have big := grow n t e
  have main := reach a h path
  have small := frame a h
  have hv := hn.large
  have six := (Nat.pow_le_pow_right (by omega : 0 < vectorSize t a.j)
    (by decide : 6 ≤ 12)).trans small
  have mass : u ≤ A.profile.mass := Mixed.Vector.bits_large (Fact.out : p.Prime).one_lt u
  have pos := A.positive.trans_le mass
  have top := (A.profile.domain_le (Mixed.factor d e)).trans
    ((A.profile.weight_le _).trans main)
  have width : w ≤ A.profile.volume := Nat.le_mul_of_pos_right _ pos
  exact ⟨(by decide : 5 ≤ 16).trans ((a.min_bound h).trans big),
    (a.measure_bound h).trans big,hn.characteristic.trans ((a.degree_bound h).trans big),
    hn.degree.trans six,mass.trans ((A.profile.mass_le _ (Mixed.factor_pos d e)).trans
      ((A.profile.weight_le _).trans main)),
    width.trans ((A.profile.volume_le _).trans main),top,hn.points.trans six,
    (le_max_left _ _).trans (hn.width.trans six),
    (le_max_right _ _).trans (hn.width.trans six),hn.gens.trans small,hr.trans small⟩

theorem uniform_price (t : Raised.Plan) (e : ℕ) :
    ∃ A b : ℕ, ∀ (n : ℕ) (q : Jobs.Transport.Query), 2 ≤ n →
      Jobs.Transport.Fits q (n ^ vectorPower t e) →
      Jobs.Transport.gate.work q + 5 ≤ A * n^b := by
  obtain ⟨A,b,ok⟩ := Jobs.Transport.Fits.polynomial Jobs.Transport.gate
  refine ⟨A,(vectorPower t e + 1) * b,fun n q hn hq => (ok _ q hq).trans ?_⟩
  rw [Nat.pow_mul,Nat.pow_succ]
  have pos : 0 < n ^ vectorPower t e := pow_pos (by omega) _
  have hu := Nat.mul_le_mul_left (n ^ vectorPower t e) hn
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end GI.Quartic.Large.Linear.Jobs.Visible
