module

public import Isomorphism.SingleExponential.Auxiliary.SmallTable.Port
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Together
public import GIMachine.First.Affine.Upper.SliceWord

@[expose] public section

/-!
# Installing a table in the labelled interpreter

The roster of a row is the ordered orbit used by the mathematical
plan. All copied points are active. The kernel condition on this
action supplies the detection condition for every row stabilizer.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.SmallTable

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Tables
open GI.Tables.SingleExponential

open GI.Quartic.TableRAM GI.Quartic.TableRAM.Primitive
open GI.Quartic.OrdinaryRAM.Regular.Layers GI.RAM.ShortRead
open GI.Tables.Fixed GI.Tables.Label

namespace Problem

variable (q : Problem)

abbrev scope := Scope.self q.number
abbrev base := q.scope.base
abbrev normalized := Plan.cells q.number q.t
abbrev packet := First.Affine.Upper.Slice.table q.base q.t.action q.normalized

variable (hs : 1 ≤ q.s)

def place : Labelled.Subsets.Place := ⟨q.session,hs,q.G,q.scope⟩

variable (j : q.Index)

abbrev roster := Label.Orbit.roster q.scope q.t.action j
abbrev first := Label.Orbit.first q.scope q.t.action j
abbrev cells := Label.Orbit.cells q.scope q.t.action q.normalized j
abbrev part := First.Affine.Upper.Slice.part q.base q.t.action q.normalized j

def restriction : Label.Restriction (q.roster j).action (q.first j) (Plan.layer q.number)
    Finset.univ q.s 0 where
  mode := .standard (.listed (Plan.order q.number))
  positive := Label.Orbit.active (Plan.positive hs)
  stable := preserves_of_act (fun _ _ _ _ => Finset.mem_univ _)
  detect := by
    have hk := (Plan.kernel q.number q.t).trans (Label.Orbit.kernel_roster q.t.action (q.roster j))
    have h := domain_univ _ (Label.Orbit.kernel (q.roster j).action (q.first j) _ hk)
    exact fun _ hg => h.lower ⟨Subgroup.mem_top _,hg⟩

def orbit : Labelled.Problem where
  x := q.session
  hd := hs
  H := q.G
  S := q.scope
  n := (q.s+1)*q.s
  m := q.s
  k := (q.roster j).points.length
  u := 0
  ρ := Plan.children q.number
  σ := Plan.column q.number
  τ := (q.roster j).action
  P := Plan.layer q.number
  i := q.first j
  A := Finset.univ
  z := q.restriction hs j
  c := q.cells j
  B := (2^q.s)^3
  area := (Plan.allowance_eq q.s).le
  small _ _ := Plan.small q.number q.t _ _

abbrev call : (q.place hs).Cmd :=
  Label.Orbit.one q.scope Plan.rates q.t hs q.t.action (Plan.positive hs)
    (.listed (Plan.order q.number)) (Plan.kernel q.number q.t) q.normalized j

theorem worker : (q.orbit hs j).worker = q.call hs j := rfl

abbrev all := Primitive.Abelian.Together.all (q.place hs) (q.call hs)

theorem log : (q.place hs).log (q.all hs) = (q.program hs).requests q.session.f := rfl

theorem result : (q.place hs).out (q.all hs) =
    Solvable.reply q.u (Plan.answer q.number q.t hs) := rfl

end Problem

end GI.RAM.Auxiliary.SingleExponential.SmallTable
