module

public import Isomorphism.LogSquared.PartitionRAM.Terminal

@[expose] public section

/-! # Match rows and results of the terminal conversion -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.PartitionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.FrameTable GI.Faithful GI.Faithful.Ordinary GI.Bound
open GI.LogSquared.Wide

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Replay
open GI.LogSquared.Wide.Wire (Family Projections Projector Responses Job Site Phase)

open GI.LogSquared.Replay.Assembly
variable {c : Rules} {w e : ℕ} (S : Assembly c w e)

variable (v : Visit) (h : S.source.Active v)
local notation "t" => Faithful.terminal v.hd v.j h.size

theorem sequence (shape : Scripted S) :
    S.mids v h = (order S v h).map (target S v h) := by
  rw [mids,shape v h,Wide.requests]
  rfl

theorem outcome (shape : Scripted S) :
    (task S v h).j.encodeReply ((plan S v h).run (answer S v h)) =
    v.j.encodeReply ((S.cut v h).run (S.result v)) := by
  rw [shape v h]
  simp only [perform,Query.run,Query.run_bind,Query.run_substitute]
  exact (restored S v h).symm

theorem same (z : (task S v h).Ask c w) :
    ((task S v h).pair S.proj S.f e z).2 =
      (S.middle v (target S v h z)).2 :=
  Wide.Wire.read_wire z.val z.property.classOK (S.result v (target S v h z))

end GI.LogSquared.PartitionRAM
end
