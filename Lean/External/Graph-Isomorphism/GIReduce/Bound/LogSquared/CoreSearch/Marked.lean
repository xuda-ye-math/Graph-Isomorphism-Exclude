module

public import GIReduce.Bound.LogSquared.CoreSearch.Orbit
public import GIReduce.Vector.Homogeneous.Quartic.System.Centralizer
public import GIReduce.Vector.Homogeneous.SingleExponential.Atoms.Orbit
public import GIReduce.Bound.LogSquared.Chief.Build

@[expose] public section

/-!
# The classified short bound is absent from the orbit algorithm
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide.CoreSearch
open GI.Service GI.Tables.Fixed GI.Vector.Homogeneous.Split.Atoms
variable {G H X : Type} [Group G] [Group H] [Fintype X] [DecidableEq X]
    [DecidableEq H] {d : ℕ} (u : Slice H G X)
    (ha : SimpleAt u.value) (hp : Group.IsPerfect (hull u.value))
    (hg : GammaHat d (hull u.value))

open GI.Vector.Homogeneous.Split

def markedScan (d : ℕ) :=
  orbit (conjugation u.π) (u.π (u.marked ha hp)) (test u.D u.π u.t u.ker (u.marked ha hp))
    u.s (budget d (Fintype.card X))

theorem marked_order (d : ℕ) :
    (markedScan u ha hp d).reps = reps u.D u.π u.s u.t u.ker (u.marked ha hp) d :=
  rfl

noncomputable def orbitPower := GI.Simple.sparseExponent GI.LogSquared.Chief.tablePower 0 * 3

noncomputable def allowance (d m : ℕ) := m^2 * (Scales.mk d).P ^ orbitPower

include hg in
theorem marked_price (main : GI.CFSG) :
    let z := markedScan u ha hp d
    max z.rounds z.peak ≤ allowance d (Fintype.card X) := by
  have : Finite H := Finite.of_injective _ u.D.faithful
  rw [allowance,orbitPower,pow_mul]
  exact (orbit_price _ _ _ _ _).trans (u.orbit_bound ha hp hg main.aut.order)

end GI.LogSquared.Wide.CoreSearch
