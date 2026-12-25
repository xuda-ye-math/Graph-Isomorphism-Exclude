module

public import Isomorphism.LogSquared.TowerRAM.Entry

@[expose] public section

/-! # Restoring a projected answer to its original orbit cell -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.RAM.First.Quartic.Inflation GI.LogSquared.Feedback
open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Focused
open GI.LogSquared.Affine.Raw (Item)
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open RecoveryPlay
open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart

open GI.Faithful.Ordinary.Frame.Mixed
open GI.Abelian.Types GI.Height GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage
open GI.LogSquared.Affine (Marker)

namespace Grid
variable {t : Setup} (u : Grid t) (i j : u.nodes)


abbrev call := u.cells.run i j
abbrev result := t.port.output (u.call i j)
abbrev out := t.port.output (u.task i j).run
abbrev packet := Affine.packet (u.numbered i).action (u.equation i j)
abbrev reply := Solvable.reply (u.numbered i).action (u.out i j)

theorem events_eq :
    t.port.log (u.task i j).run = t.port.log (u.call i j) := by
  simp only [call,cells,task,OrbitCell.fill,Marker.back,Equations.Solution.charge,
    Sweep.Port.log,events,choice,gamma,Setup.port]
  rw [Query.requests,Query.requests_bind,Query.requests,Query.requests,List.append_nil]

theorem answer :
    (u.result i j).data =
      Marker.entry u.gamma i (u.choice i) u.q.task.leaf.simple u.hn j (u.out i j) := by
  simp only [result,out,call,cells,task,OrbitCell.fill,Marker.back,Equations.Solution.charge,
    Sweep.Port.output,choice,gamma,Setup.port]
  rw [Query.run,Query.run_bind,Query.run,Query.run]

theorem same : (u.task i j).run = (u.entry i j).solve.run := by
  simp only [task,OrbitCell.question,Cell.solve,entry,frame,equation,numbered,OrbitCell.node,
    choice,gamma]

theorem record : Receipt t.main .cell t.e t.port (u.packet i j) (t.port.log (u.call i j))
    (u.reply i j) := by
  unfold reply out
  rw [← u.events_eq,u.same]
  exact (u.entry i j).receipt

end Grid

end GI.LogSquared.Wide.Wire.TowerPlay
end
