module

public import GIReduce.Bound.LogSquared.Stages.Stamped
public import Isomorphism.LogSquared.GuardRAM.Handler
public import Isomorphism.LogSquared.GuardRAM.Cast

@[expose] public section

/-! # Recovering a masked ordinary frame from a valid probe -/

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
open GI.Abelian.Preliminary GI.Vector.Affine.Frame.Types GI.Abelian.Types
variable (b₀ : Tables.Answer (v.item.task.Γ v.frame))
    (a₀ : v.item.task.PrincipalRequest v.frame v.item.inside v.live)
    (ha : v.item.task.LinearFits v.frame v.item.inside v.live a₀)
    (h : Track.Reaches R e (v.item.task.preliminaryState v.frame v.item.inside v.live))
    (go : Route v X c w u (.preliminary b₀ a₀ ha) h)


set_option maxHeartbeats 1100000 in

theorem only_stamped (main : GI.CFSG) (r : Reserve R e c u) (a fee : ℕ)
    (budget : Track.returnCost j e a + fee + fee ≤ work) (one : 1 ≤ calls)
    (hb : ProbeValid v b₀) (start : linearStart v b₀ a₀ ha h go work calls) (f : Inputs R c w u) :
    Only (jobs R e hd X) (.inr (.inr (.inl (replace v (.preliminary b₀ a₀ ha) h)))) ((stamped v b₀ a₀ ha h go main r a fee budget one hb start).visits f) := by
  let q := v.item.task
  let F := v.frame
  let hu := v.item.inside
  let live := v.live
  let he := v.exact
  have pos : 1 ≤ total (q.typeWeight F) :=
    (q.principal_pos F).trans_eq (q.total_mass F).symm
  dsimp only [stamped,id]
  erw [recorded_mass _ _ _ _ _ go _ _ _ (q.total_mass F).symm]

  exact only_handlers (q.principal_cut F hu live he b₀ hb)
    (q.principalGenerators F hu live) (q.principal_generated F hu live)
    (q.principal_class F he) (q.principalLayout F hu live he b₀)
    (q.principal_geometry F hu live he b₀ hb) (q.principal_bounded F hu live he b₀)
    (q.principal_moves F) (image_iso q.leaf.simple) main
    (q.type_admissible F) pos go r hd h rfl
    (gate := q.principalGate F hu live b₀ a₀) a fee
    a₀ (q.principalLifts F hu live he b₀ a₀) (fun hg => hg.2.2) budget one start f (q.principal_masked F hu live he b₀)

end GI.LogSquared.Wide.Stages
end
