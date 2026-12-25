module

public import GIReduce.Bound.LogSquared.Stages.Continue
public import GIReduce.Bound.LogSquared.Stages.Marked
public import GIReduce.Bound.LogSquared.Active.Geometry

@[expose] public section

/-!
# Both recursive returns on the actual marked orbit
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

open Active
variable (v : Active.Packet R e hd) (go : At R e hd X c w u (.inl v))

abbrev markedStart (work calls : ℕ) :=
  let C := presentation v.item v.seed v.mark
  FirstStep C (interpret v.item v.seed v.nonprincipal v.mark)
    (guard v.item v.seed v.nonprincipal v.mark v.request) go work calls
    (C.firstTest v.request (chartLifts v.item v.seed v.mark v.request))

set_option maxHeartbeats 1100000 in
def orbit (main : GI.CFSG) (r : Reserve R e c u) (a fee : ℕ)
    (budget : Track.returnCost j e a + fee + fee ≤ work) (one : 1 ≤ calls)
    (start : markedStart v go work calls) : markedPlan v go work calls := by
  let q := v.item.task
  let N := v.numbered
  exact continueChart (cut v.item v.seed v.nonprincipal v.mark)
    N.gens N.generated (q.orbitStructure_class v.frame v.seed v.nonprincipal v.exact)
    (Active.layout v.item v.seed v.mark) (geometry v.item v.live v.seed v.nonprincipal v.mark)
    (layout_bounded v.item v.seed v.mark) (q.orbit_moves v.frame v.seed v.nonprincipal)
    (q.orbit_uniform v.frame v.seed v.nonprincipal) main
    (q.orbit_admissible v.frame v.seed v.nonprincipal v.live)
    (q.orbitMass_pos v.frame v.seed v.nonprincipal v.live)
    go r hd v.path rfl (gate := guard v.item v.seed v.nonprincipal v.mark v.request)
    a fee v.request (chartLifts v.item v.seed v.mark v.request)
    (fun _ => Active.full v.item v.seed v.nonprincipal v.mark v.request) budget one start

end GI.LogSquared.Wide.Stages
end
