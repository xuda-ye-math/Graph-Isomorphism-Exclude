module

public import GIReduce.Bound.LogSquared.Stages.Family
public import GIReduce.Abelian.Types.Ordinary.Quartic.Principal

@[expose] public section

/-!
# The principal preliminary script uses the saved probe as its denominator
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
attribute [local instance] Task.finiteImage Task.typeDecidable Task.typeFintype

variable (v : Principal.Packet R e hd)
abbrev replace (t : Principal.Question v.item v.live) (h : Track.Reaches R e t.state) :
    Principal.Packet R e hd := { v with question := t, path := h }

abbrev Route (X : Tariff.Auxiliary.{i}) (c : Rules) (w u : ℕ)
    (t : Principal.Question v.item v.live) (h : Track.Reaches R e t.state) :=
  At R e hd X c w u (.inr (.inl (replace v t h)))

variable (b₀ : Tables.Answer (v.item.task.Γ v.frame))
    (a₀ : v.item.task.PrincipalRequest v.frame v.item.inside v.live)
    (ha : v.item.task.LinearFits v.frame v.item.inside v.live a₀)
    (h : Track.Reaches R e (v.item.task.preliminaryState v.frame v.item.inside v.live))
    (go : Route v X c w u (.preliminary b₀ a₀ ha) h)

abbrev linearPlan (work calls : ℕ) :=
  handlers (v.item.task.principalDirect v.frame v.item.inside v.live v.exact b₀) a₀
    (v.item.task.principalLifts v.frame v.item.inside v.live v.exact b₀ a₀)
    (v.item.task.principalInterpret v.frame v.item.inside v.live)
    (v.item.task.principalGate v.frame v.item.inside v.live b₀ a₀)
    go (v.item.task.principalMass v.frame) work calls

def linearAction (fee : ℕ) (t : linearPlan v b₀ a₀ ha h go work calls) :
    Wide.Action go (fee + (0 + 3*work)) (3*calls) :=
  charge go _ _ fee (stageAction _ _ _ _ _ go _ _ _ t
    (v.item.task.principal_script_spec v.frame v.item.inside v.live v.exact b₀ a₀)
    rfl rfl (fun z => z) (fun _ f hb hy => f ⟨hb,hy⟩))

end GI.LogSquared.Wide.Stages
end
