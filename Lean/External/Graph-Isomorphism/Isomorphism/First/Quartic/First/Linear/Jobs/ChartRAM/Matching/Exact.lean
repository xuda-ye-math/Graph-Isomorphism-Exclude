module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Matching.Stage

@[expose] public section

/-!
# Equality with the scheduled matching fragment

The two rejection tests and the terminal computation agree with
the fragment as programs. In all cases the fragment visits no mixed
children, even when the focused routine asks table questions.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.Faithful.Ordinary GI.RAM.ShortRead.Pullback
open GI.Quartic.OrdinaryRAM.Regular GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.RowFocus (Port Ports)

namespace Matching

open GI.Bound GI.Tasks GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Enumeration

namespace Stage

universe v z

variable (a : Stage) {B : Branch.{v,z,0}} {node : B.Node}
    (gate : Prop) (go : B.Calls (fun y : a.R.Request a.t.rules => y.val.Reply) node)
    (normalized : gate → a.x.r.Normalized a.x.q a.x.π a.x.e)
    (selected : a.x.C.selected = true)

abbrev fragment :=
  a.x.C.enumerationMatchingStep a.x.r a.x.M a.x.q gate go a.x.cut.toValid a.x.moves a.x.onto
    a.x.uniform a.x.geometry.rows a.x.gamma a.x.U a.ord a.hd a.ha a.scope a.allotted
    a.price a.T a.correct a.priced a.size a.rows a.width a.top normalized selected

set_option maxHeartbeats 800000 in
theorem exact :
    (a.fragment gate go normalized selected).body = (a.call selected).program ∧
    (a.fragment gate go normalized selected).visits a.f = [] := by
  unfold fragment Cover.Chart.enumerationMatchingStep Match.Motion.enumerationRoute Call.program
  dsimp only
  split
  · rename_i hs
    have side : (a.call selected).same = true := hs
    rw [dite_eq_left side]
    unfold Match.dispatch Call.dispatch
    dsimp only
    split
    · rename_i ok
      have live : ((a.call selected).pair side).test = true := ok
      rw [dite_eq_left live]
      exact ⟨rfl,rfl⟩
    rename_i ok
    have fail : ((a.call selected).pair side).test ≠ true := ok
    rw [dite_eq_right fail]
    exact ⟨rfl,rfl⟩
  rename_i hs
  have side : (a.call selected).same ≠ true := hs
  rw [dite_eq_right side]
  exact ⟨rfl,rfl⟩

end Stage
end Matching
end GI.Quartic.Large.Linear.Jobs.ChartRAM


