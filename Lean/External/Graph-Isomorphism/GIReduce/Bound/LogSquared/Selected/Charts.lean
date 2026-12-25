module

public import GIReduce.Bound.LogSquared.Selected.First
public import GIReduce.Bound.LogSquared.Stages.Install

@[expose] public section

/-!
# The two selected chart calls use the same short comparison service
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Selected
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
  GI.Faithful.Ordinary.Frame
open Focused
universe v z

open GI.Faithful.Ordinary.Elementary Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
attribute [local instance] Task.finiteImage Task.typeDecidable Task.typeFintype
universe i
variable {d w u N e work calls : ℕ} {j : Internal d} {c : Rules} {hd : 5 ≤ d}
    {R : Frame j} {X : Tariff.Auxiliary.{i}} (main : GI.CFSG)
    (P : Early.Space R c w u N e) (T : TablesAt R c w u N work calls) (fee : ℕ)


set_option maxHeartbeats 1100000 in
def marked (v : Active.Packet R e hd) (go : Stages.At R e hd X c w u (.inl v)) :
    Stages.markedStart v go (cost (Early.degree j e) fee work)
      (Route.count (Early.degree j e) (Early.degree j e) calls) := by
  let q := v.item.task
  let z := v.seed
  let b := v.nonprincipal
  let F := v.frame
  let a := v.live
  exact first (Active.presentation v.item z v.mark) v.request
    (Active.chartLifts v.item z v.mark v.request) (Active.interpret v.item z b v.mark)
    (Active.guard v.item z b v.mark v.request) go
    (Active.presentation_valid v.item z b v.mark) (q.orbit_moves F z b)
    (q.orbitStructure F z b).top_onto (q.orbit_uniform F z b)
    (Active.geometry v.item a z b v.mark).rows (q.orbitStructure_class F z b v.exact)
    (q.orbitNumbered F v.exact) v.numbered.gens v.numbered.generated
    (q.orbit_admissible F z b a) main v.path P T fee (fun hg => hg)

open GI.Vector.Affine.Frame.Types GI.Abelian.Types
variable (v : Principal.Packet R e hd)
    (b₀ : Tables.Answer (v.item.task.Γ v.frame))
    (a₀ : v.item.task.PrincipalRequest v.frame v.item.inside v.live)
    (ha : v.item.task.LinearFits v.frame v.item.inside v.live a₀)
    (h : Track.Reaches R e (v.item.task.preliminaryState v.frame v.item.inside v.live))
    (go : Stages.Route v X c w u (.preliminary b₀ a₀ ha) h)

set_option maxHeartbeats 1100000 in
def linear (hb : Stages.ProbeValid v b₀) :
    Stages.linearStart v b₀ a₀ ha h go (cost (Early.degree j e) fee work)
      (Route.count (Early.degree j e) (Early.degree j e) calls) := by
  let q := v.item.task
  let F := v.frame
  let hu := v.item.inside
  let a := v.live
  let he := v.exact
  exact first (q.principalDirect F hu a he b₀) a₀ (q.principalLifts F hu a he b₀ a₀)
    (q.principalInterpret F hu a) (q.principalGate F hu a b₀ a₀) go
    (q.principal_direct_valid F hu a he b₀ hb) (q.principal_moves F)
    ((q.orbitProjection F).top_onto q.leaf.frame.action) (image_iso q.leaf.simple)
    (q.type_nontrivial F a) (q.principal_class F he) (q.orbitNumbered F he)
    (q.principalGenerators F hu a) (q.principal_generated F hu a)
    (q.type_admissible F) main h P T fee (fun hg => hg.2.1)

end GI.LogSquared.Wide.Selected
end
