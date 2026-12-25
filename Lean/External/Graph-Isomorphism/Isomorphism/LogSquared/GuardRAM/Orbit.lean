module

public import GIReduce.Bound.LogSquared.Stages.Orbit
public import Isomorphism.LogSquared.GuardRAM.Handler

@[expose] public section

/-! # The marked handler returns only to masked ordinary frames -/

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

open Active
variable (v : Active.Packet R e hd) (go : At R e hd X c w u (.inl v))

set_option maxHeartbeats 1100000 in

theorem only_orbit (main : GI.CFSG) (r : Reserve R e c u) (a fee : ℕ)
    (budget : Track.returnCost j e a + fee + fee ≤ work) (one : 1 ≤ calls)
    (start : markedStart v go work calls) (f : Inputs R c w u) :
    Only (jobs R e hd X) (.inr (.inl v)) ((orbit v go main r a fee budget one start).visits f) := by
  let q := v.item.task
  let N := v.numbered
  exact only_handlers (cut v.item v.seed v.nonprincipal v.mark)
    N.gens N.generated (q.orbitStructure_class v.frame v.seed v.nonprincipal v.exact)
    (Active.layout v.item v.seed v.mark) (geometry v.item v.live v.seed v.nonprincipal v.mark)
    (layout_bounded v.item v.seed v.mark) (q.orbit_moves v.frame v.seed v.nonprincipal)
    (q.orbit_uniform v.frame v.seed v.nonprincipal) main
    (q.orbit_admissible v.frame v.seed v.nonprincipal v.live)
    (q.orbitMass_pos v.frame v.seed v.nonprincipal v.live)
    go r hd v.path rfl (gate := guard v.item v.seed v.nonprincipal v.mark v.request)
    a fee v.request (chartLifts v.item v.seed v.mark v.request)
    (fun _ => Active.full v.item v.seed v.nonprincipal v.mark v.request) budget one start f (Active.masked v.item v.seed v.mark)

end GI.LogSquared.Wide.Stages
end
