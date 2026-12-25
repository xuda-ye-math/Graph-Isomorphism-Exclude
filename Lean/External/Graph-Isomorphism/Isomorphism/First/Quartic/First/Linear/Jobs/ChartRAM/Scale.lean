module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Profiles
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.OrbitSize
public import Isomorphism.First.Quartic.Ordinary.Residual.Credit

@[expose] public section

/-!
# A common power for the two chart ports

Both presentations are bounded in the ordinary invocation. The orbit
profile uses the simple group order bound only. The power of the credit
depends on the installed plan through its orbit domain and order exponent.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.Bound GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Faithful.Ordinary.Elementary
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

def principalLimit (t : Raised.Plan) :=
  Elementary.Available.extent.substitute (OrbitSolver.domain t)

def orbitLimit (t : Raised.Plan) :=
  (OrbitSolver.extent t.a).substitute (OrbitSolver.domain t)

def chartPower (t : Raised.Plan) : ℕ :=
  1 + (principalLimit t).param + (principalLimit t).size +
    (orbitLimit t).param + (orbitLimit t).size

variable {d e k n : ℕ} {hd : 5 ≤ d} {t : Raised.Plan}
    {U : Installation t e hd k} (a : Invocation U) (h : a.credit ≤ n)

include h

private theorem small : a.j.measure ≤ n ^ chartPower t :=
  (a.measure_bound h).trans (Nat.le_self_pow (by unfold chartPower; omega) _)

private theorem allowance (p : Monomial) (hp : p.param + p.size ≤ chartPower t) :
    p.eval (Scales.mk d).P a.j.measure ≤ n ^ chartPower t := by
  have hn := a.two h
  apply (p.monotone (a.param_bound h) (a.measure_bound h)).trans
  rw [Monomial.eval,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by omega) hp

theorem principal_fits (L : First a.R t hd k) (b : L.Saved) (y : L.Chart) (hy : L.fits y) :
    Fits (principalQuery L b y) ((n ^ chartPower t)^8) := by
  refine (principal_profile L b y hy).fits ?_ (small a h)
  refine (L.task.linear_count_bound L.frame L.equation.source.inside L.equation.live).trans ?_
  apply (Elementary.Available.extent.mono_size _ L.scope.measure).trans
  rw [← Monomial.substitute_eval]
  exact allowance a h (principalLimit t) (by unfold chartPower; omega)

theorem orbit_fits (z : Orbit.Job a.R t e hd k) :
    Fits (orbitQuery z) ((n ^ chartPower t)^8) := by
  refine (orbit_profile z).fits ?_ (small a h)
  let y := z.data
  apply (y.task.orbitCount_width_order y.frame y.seed y.live U.S.order).trans
  apply ((OrbitSolver.extent t.a).mono_size _ y.scope.measure).trans
  rw [← Monomial.substitute_eval]
  exact allowance a h (orbitLimit t) (by unfold chartPower; omega)

end GI.Quartic.Large.Linear.Jobs.ChartRAM

