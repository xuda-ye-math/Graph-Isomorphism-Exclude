module

public import Isomorphism.LogSquared.SyncRAM.Projection
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.First

@[expose] public section

/-! # Extract the projection from the original attachment word and charge its reply -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload.Joint
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Bound GI.Tasks GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM.Regular.Layers GI.LogSquared.Feedback
open GI.Quartic.Large.Linear
open GI.LogSquared.Wide.Focused Track VectorEntry.Carrier
open scoped IsMulCommutative GI.Faithful.Layer.Slice
variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
variable {e : ℕ}
set_option maxRecDepth 3200
set_option maxHeartbeats 850000

open GI.Abelian.Preliminary GI.Abelian.Preliminary.Cover GI.Service GI.Height
open GI.Faithful.Ordinary.Frame.Mixed
open GI.RAM.ShortRead.Pullback
open VectorEntry
open Jobs.ChartRAM
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

variable {main : GI.CFSG} {x : α → Host e} {v : ∀ i, Visit (x i) main}

structure Known (Γ : Formula.Context α) {x : α → Host e} (v : ∀ i, Visit (x i) main) : Prop where
  display : Host.Shown Γ x
  data : Jobs.Join.Data Γ (fun i => (v i).q)

namespace Known
variable (u : Known Γ v)
include u

theorem reindex (f : β → α) : Known (Γ.reindex f) (fun i => v (f i)) :=
  ⟨u.display.reindex f,u.data.pull f id (fun _ _ => rfl)⟩

theorem table :
    Plays Γ (fun i => (x i).port.log (v i).head.call) (fun i => (v i).head.response) :=
  LinearPlay.play u.display.tables
    (fun i => ⟨(v i).head,rfl,rfl,rfl,rfl,rfl⟩) u.data.jointDegree u.data.numbered
      (u.data.packet (fun i => (v i).gate))

theorem first : Plays Γ (fun i => (v i).frontLog) (fun i => (v i).frontWord) := by
  have hw : Plays Γ (fun i => (x i).port.log (v i).head.call)
      (fun i => GI.RAM.ShortRead.Pullback.reply (v i).a.projectedTop.action
        (GI.Tables.shrink (v i).a.projectedTop ((x i).port.output (v i).head.call))) := by
    apply Plays.finish u.table
    intro β f recv
    exact GI.Quartic.TableRAM.shrinkWord (fun i => (v (f i)).a.projectedTop)
      (fun i => (x (f i)).port.output (v (f i)).head.call) (u.data.jointDegree.reindex f) recv
  exact hw.congr (fun i => (v i).first_log)
    (fun i => congrArg (GI.RAM.ShortRead.Pullback.reply (v i).a.projectedTop.action)
      (v i).first_result)

end Known

end GI.LogSquared.Wide.Wire.Payload.Joint
end
