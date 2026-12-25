module

public import GIReduce.Bound.LogSquared.CoreSearch.Marked

@[expose] public section

/-!
# The stopped traversal returns the same ordered centralizer generators
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide.CoreSearch
open GI.Service GI.Tables.Fixed GI.Vector.Homogeneous.Split.Atoms
variable {G H X : Type} [Group G] [Group H] [Fintype X] [DecidableEq X]
    [DecidableEq H] {d : ℕ} (u : Slice H G X)
    (ha : SimpleAt u.value) (hp : Group.IsPerfect (hull u.value))
    (hg : GammaHat d (hull u.value))

open GI.Vector.Homogeneous.Split

def roster (d : ℕ) :=
  (markedScan u ha hp d).reps.map (point u.π (u.π (u.marked ha hp)))

theorem roster_eq (d : ℕ) :
    roster u ha hp d = points u.D u.π u.s u.t u.ker (u.marked ha hp) d := by
  rw [roster,marked_order]
  rfl

include hg in
theorem complete (x : Orbit u.π (u.π (u.marked ha hp))) : x ∈ roster u ha hp d := by
  rw [roster_eq]
  exact covers u.D u.π u.onto u.s u.full u.t u.ker (u.marked ha hp)
    (u.valid ha hp).1 (u.marked_perfect ha hp) (u.marked_bounded ha hp hg) x

def fast (l : List H) :=
  let _ := equality u.D u.π u.t u.ker (u.marked ha hp)
  let _ := Fintype.ofList _ (complete u ha hp hg)
  u.D.reduce (u.D.ρ.kernelList (action u.π (u.π (u.marked ha hp))) u.D.points
    (roster u ha hp d) l)

theorem fast_eq (l : List H) :
    fast u ha hp hg l = centralize u.D u.π u.onto u.s u.full u.t u.ker u.a ha hp hg l := by
  rfl

end GI.LogSquared.Wide.CoreSearch
