module

public import Isomorphism.LogSquared.TowerRAM.Project

@[expose] public section

/-! # The matrix is followed by one checked head match -/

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


variable (ht : u.H.Exact) (ok : u.check ht)

abbrev split := (Equations.head (u.top ht) (Early.letters t.R)).split

theorem seen :
    ∃ (bound : (u.table ht ok).measure (u.top ht) ≤ t.port.N)
      (margin : Labels.Margin (u.split ht) t.port.F t.port.c t.port.w t.port.u t.port.N),
      (u.matchTop ht ok).body =
        (t.port.tables (u.split ht) (u.table ht ok) bound margin).body := by
  have b := (u.q.task.orbit_packet u.H u.z u.hn ht u.matrix ok).trans u.room
  have top := (u.q.task.top_size u.H ht).trans u.hs.top
  exact ⟨b,(Equations.headCapacity t.main t.y t.space top).fits
    (Equations.head (u.top ht) (Early.letters t.R)) (u.table ht ok) b,rfl⟩

theorem project_log : t.port.log (u.matchTop ht ok).body = t.port.log (u.project ht) := by
  dsimp only [project,matchTop,Sweep.Port.log,GI.LogSquared.Feedback.events,Setup.port]
  rw [Active.project,dite_eq_left ok,Query.requests_bind,Query.requests,List.append_nil]

theorem timeline :
    t.port.log u.batch ++ t.port.log (u.project ht) = t.port.log (u.run ht) := by
  simp only [Sweep.Port.log,GI.LogSquared.Feedback.events,run,Active.run,Setup.port,
    Query.requests_bind,Query.requests,List.append_nil,List.flatMap_append,project,
    batch,matrix,Sweep.Port.output]

theorem output :
    (t.port.output (u.run ht)).val = (u.matrix,(t.port.output (u.project ht)).val) := by
  simp only [run,Active.run,Setup.port,Sweep.Port.output,Query.run_bind,Query.run,Active.pack,
    matrix,batch,project]

end Grid

end GI.LogSquared.Wide.Wire.TowerPlay
end
