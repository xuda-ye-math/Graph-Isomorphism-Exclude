module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.General.Port
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Diagonal.Test

@[expose] public section

/-!
# Transporting joint comparisons to a common table port

The installed rates need only agree propositionally with each
frame's plan. The transport changes neither the table requests
nor the projected answer.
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

variable (a : Stage) {r : Tables.Rates} (e : a.t.rates = r)

def port : Port r := ⟨a.x.d,a.j,a.R,a.t.rules,e ▸ a.S.tables,a.f,a.header⟩

theorem table_eq : HEq (a.port e).T a.S.tables := by subst r; rfl
theorem correct : (a.port e).T.Correct := by subst r; exact a.S.correct

variable (hs : a.same = true)

include e in
theorem options : (a.pair hs).FocusOptions a.R a.t.rules r a.p a.n := by
  subst r
  exact a.access hs

variable (ok : (a.pair hs).test = true)

abbrev transported :=
  Joint.program (a.port e) (a.pair hs) (a.options e hs) ok a.y.shift

theorem accept_log : a.log = (a.port e).log (a.transported e hs ok) := by
  subst r
  unfold log program
  rw [dite_eq_left hs,dispatch,dite_eq_left ok,Port.log_bind]
  exact List.append_nil _

theorem accept_word :
    a.word = reply a.x.X.cover (a.decode hs ((a.port e).output (a.transported e hs ok))) := by
  subst r
  rw [a.x.reply_eq]
  unfold word program
  rw [dite_eq_left hs,dispatch,dite_eq_left ok,Port.output,GI.Query.run_bind]
  dsimp only [GI.Query.run, transported, Joint.program, focus, Port.output, port, native]
  rfl

theorem unequal (hne : a.same ≠ true) : a.log = [] ∧ a.word = [false] := by
  unfold log word program
  rw [dite_eq_right hne]
  exact ⟨rfl,rfl⟩

theorem reject (hn : (a.pair hs).test ≠ true) : a.log = [] ∧ a.word = [false] := by
  unfold log word program
  rw [dite_eq_left hs,dispatch,dite_eq_right hn]
  exact ⟨rfl,rfl⟩

end Stage
end General
end GI.Quartic.Large.Linear.Jobs.ChartRAM

