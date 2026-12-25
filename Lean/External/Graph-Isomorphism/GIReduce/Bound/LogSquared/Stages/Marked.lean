module

public import GIReduce.Bound.LogSquared.Stages.Family

@[expose] public section

/-!
# Installation on the reached marked packet with a full kernel answer
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Stages
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}}
open GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage

variable (v : Active.Packet R e hd) (go : At R e hd X c w u (.inl v))

abbrev markedPlan (work calls : ℕ) :=
  handlers (Active.presentation v.item v.seed v.mark) v.request
    (Active.chartLifts v.item v.seed v.mark v.request)
    (Active.interpret v.item v.seed v.nonprincipal v.mark)
    (Active.guard v.item v.seed v.nonprincipal v.mark v.request)
    go v.mass work calls

def markedAction (fee : ℕ) (t : markedPlan v go work calls) :
    Wide.Action go (fee + (0 + 3*work)) (3*calls) :=
  charge go _ _ fee (stageAction _ _ _ _ _ go _ _ _ t
    (Active.script_spec v.item v.seed v.nonprincipal v.mark v.request)
    rfl rfl (fun a => a) (fun _ h => h))

end GI.LogSquared.Wide.Stages
end
