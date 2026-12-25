module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Projected
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Problem

@[expose] public section

/-!
# The exact active restriction used in a direct merge

The allowance sent to the interpreter is the builder's polynomial
majorant. It is available from the original packet and does not
reveal any group-theoretic information. The direct section only uses
numbered or natural-letter labels, so it has zero mixed width.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Tables.Fixed
open GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Tables.Fixed.Joint
open GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian (fits proofWide modeCode)
open GI.Graph.FirstPlans.Frame.Layers.Active (runtimeWidth)

namespace Scene

variable {r : Rates} {a : ℕ} (x : Scene r a) (h : ¬ IsMulCommutative x.factor.U)

abbrev bound := (OrderLocator.finalRates r a).localPrice.work.eval
  (Scales.mk x.d).P (x.t.measure x.R)

theorem area : Label.allowance (x.chosen h).m (x.chosen h).width ≤ x.bound := by
  have hp : x.s + 1 ≤ x.t.measure x.R := by have := x.t.header x.R; omega
  have hn : (x.joint h).n ≤ (x.t.measure x.R)^4 :=
    x.task.rows.trans (Nat.le_self_pow (by decide) _)
  obtain ⟨z,he,_,hz,_⟩ := OrderLocator.ready r x.hd x.aut (x.joint h) _
    (proofWide x.y x.factor h) (x.t.min_measure x.R) hp hn (x.task.first_short x.factor h)
  change some (x.chosen h) = some z at he
  rw [Option.some.inj he]
  exact hz

abbrev restriction := (x.joint h).extension.restriction (x.chosen h).labels

set_option maxHeartbeats 800000 in
private theorem restriction_mode :
    runtimeWidth (x.restriction h).mode = 0 ∧
      modeCode (x.restriction h).mode = modeCode (x.chosen h).labels.mode := by
  let P := fun z : (x.joint h).Labels =>
    let m := ((x.joint h).extension.restriction z.labels).mode
    runtimeWidth m = 0 ∧ modeCode m = modeCode z.labels.mode
  by_cases hs : x.Small h
  · exact (congrArg P (x.numbered_eq h hs)).mpr ⟨rfl,rfl⟩
  · exact (congrArg P (x.letters_eq h hs)).mpr ⟨rfl,rfl⟩

theorem no_mixed : runtimeWidth (x.restriction h).mode = 0 :=
  (restriction_mode x h).1

theorem mode :
    Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian.modeCode (x.restriction h).mode =
      Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian.modeCode (x.chosen h).labels.mode :=
  (restriction_mode x h).2

abbrev actor := (x.joint h).extension.points (x.chosen h).points

abbrev problem : Labelled.Problem where
  x := x.inner h
  hd := (by decide : 1 ≤ 5).trans x.hd
  H := (x.link h).J
  group := (x.link h).J.toGroup
  S := (x.link h).U
  n := (x.chosen h).n
  m := (x.chosen h).m
  k := (x.joint h).degree
  u := (x.chosen h).width
  ρ := x.actor h
  σ := (x.joint h).extension.parents (x.chosen h).layer
  τ := x.motion h
  P := (x.joint h).extension.layer (x.chosen h).layer
  i := (x.joint h).origin
  A := (x.chosen h).active
  z := x.restriction h
  c := x.matrix h
  B := x.bound
  area := x.area h
  small := (x.project h).compact (x.cells h)

end Scene
end GI.Quartic.TableRAM.Primitive

