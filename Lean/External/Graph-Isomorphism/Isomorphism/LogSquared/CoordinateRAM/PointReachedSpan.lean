module

public import Isomorphism.LogSquared.CoordinateRAM.PointReachedInputs

@[expose] public section

/-! # Use the actual span response to select the successful prefix computation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq

open GI.RAM.ShortRead
namespace BranchPlan

namespace Reached
variable {a : PointBoard} [Fintype a.I] {r : ℕ} {d : a.BranchPlan r}
    (l : Reached d) (u : Stored d)

abbrev bundle := a.bundleAt u.model d.layout u.left u.right u.src l.t l.k l.j l.q l.ht l.hq
abbrev space := a.D.context u.model
abbrev Batch := batch a.D l.k.val
abbrev Eligible := eligible a.D (space u) u.left l.k
abbrev labels := GI.LogSquared.Positions.Mixed.Chart.ones a.D (space u) u.left

theorem miss (h : l.spanAnswer u = none) : l.pairAnswer u = none := by
  unfold pairAnswer prefixReply chosenAt suppliedAt GI.LogSquared.Positions.Mixed.Chart.unpack
  split
  · rfl
  rename_i c he
  exact (Option.some_ne_none c (he.symm.trans h)).elim

structure Hit where
  c : GeneratorCoset l.Batch
  ok : l.spanAnswer u = some c

variable {l u} (b : l.Hit u)

namespace Hit
abbrev exactSpan :=
  answer_success a.D a.embedFixed (space u) u.left u.right l.t.val l.k l.j l.q
    (l.bundle u).span b.c b.ok

abbrev start := pivotOf a.D a.embedFixed (space u) u.left u.right l.t.val l.k l.j l.q
  b.c b.exactSpan
abbrev gens := spanList a.D a.embedFixed (space u) u.left u.right l.t.val l.k l.j l.q
  b.c b.exactSpan
theorem top : listGroup b.gens = ⊤ :=
  span_top a.D a.embedFixed (space u) u.left u.right l.t.val l.k l.j l.q b.c b.exactSpan

abbrev children := (l.bundle u).children b.c b.ok
abbrev light := providedReply a.D a.embedFixed (space u) u.left u.right (labels u)
  l.t.val l.k l.j l.q b.start (a.D.pulled u.model).disjoint b.gens b.top b.children

def result := ((GI.LogSquared.Positions.Mixed.Chart.prepare a.D a.embedFixed
  (space u) u.left l.k b.gens b.top).run b.light).run
    (onProduct a.D a.embedFixed (space u) u.left l.k d.layout a.s)

theorem answer : l.pairAnswer u = b.result := by
  unfold pairAnswer prefixReply chosenAt suppliedAt GI.LogSquared.Positions.Mixed.Chart.unpack
  split
  · rename_i he
    exact (Option.some_ne_none b.c (b.ok.symm.trans he)).elim
  rename_i c he
  obtain rfl : c = b.c := Option.some.inj (he.symm.trans b.ok)
  rfl

end Hit
end Reached
end BranchPlan

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
