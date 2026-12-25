module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.General.Stage
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Callback.Records

@[expose] public section

/-!
# The paired computation on the actual callback wire

Both rejection branches have no requests or visits. The successful
branch asks only the direct table questions. It then projects and
packs the joint answer, without a mixed recursive child.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Tasks GI.Height GI.Quartic.Large.Linear.Engine
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Quartic.OrdinaryRAM

open GI.Quartic.OrdinaryRAM.Regular

open GI.Quartic.OrdinaryRAM.Regular.RowFocus (Port Ports)
open GI.Bound

namespace General

namespace Stage

universe v z

variable (a : Stage) {B : Branch.{v,z,0}} {node : B.Node}
    (gate : Prop) (go : B.Calls (fun y : a.R.Request a.t.rules => y.val.Reply) node)
    (normalized : gate → (Match.side a.x.q a.x.left).map a.x.π =
      (Match.side a.x.q a.x.right).map a.x.π ∧ a.x.left.rep = 1 ∧
      a.x.π (a.x.q a.x.right.rep) = 1)

abbrev fragment :=
  GeneralPair.enumerationReached a.x.C a.x.simple a.x.q gate go a.x.cut.toValid a.x.moves a.x.onto
    a.x.uniform a.x.geometry.rows a.x.gamma a.x.U a.S a.budget a.ha a.adm
    a.reach a.hm a.selected normalized

set_option maxHeartbeats 800000 in
theorem exact :
    (a.fragment gate go normalized).body = a.program ∧
    (a.fragment gate go normalized).visits a.f = [] := by
  unfold fragment GeneralPair.enumerationReached GeneralPair.enumerationMatching GeneralPair.enumerationRoute program
  dsimp only
  split
  · rename_i hs
    have side : a.same = true := hs
    rw [dite_eq_left side]
    unfold Match.dispatch dispatch
    dsimp only
    split
    · rename_i ok
      have live : (a.pair side).test = true := ok
      rw [dite_eq_left live]
      exact ⟨rfl,rfl⟩
    rename_i ok
    have fail : (a.pair side).test ≠ true := ok
    rw [dite_eq_right fail]
    exact ⟨rfl,rfl⟩
  rename_i hs
  have side : a.same ≠ true := hs
  rw [dite_eq_right side]
  exact ⟨rfl,rfl⟩

variable {X : Tariff.Auxiliary.{v}} (A : AuxWire X)
    (P : (Mixed.family a.R a.e X).Program (fun q : a.R.Request a.t.rules => q.val.Reply))
    (y : Mixed.Ticket a.R a.e ⊕ X.Job)

theorem physical (header : a.header = false :: Codec.nat.put a.j.measure) :
    let x := a.fragment gate (P.recall y) normalized
    Callback.visible A P a.f y (x.visits a.f) (x.body.requests a.f) a.log ∧
      a.word = reply a.x.H.subtype (x.body.run a.f) := by
  obtain ⟨body,vis⟩ := a.exact gate (P.recall y) normalized
  constructor
  · rw [vis,body]
    have io : a.native.io = Callback.external a.f := by
      funext q
      change (a.header ++ q.val.encode,_) = _
      rw [header]
      rfl
    unfold log Port.log
    rw [io]
    exact Callback.direct A P a.f y _
  rw [body]

end Stage
end General
end GI.Quartic.Large.Linear.Jobs.ChartRAM

