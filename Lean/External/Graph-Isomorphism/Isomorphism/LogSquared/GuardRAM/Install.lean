module

public import GIReduce.Bound.LogSquared.Stages.Install
public import Isomorphism.LogSquared.GuardRAM.Admissible
public import Isomorphism.LogSquared.GuardRAM.Orbit
public import Isomorphism.LogSquared.GuardRAM.History

@[expose] public section

/-! # Admissibility for every branch of the staged driver -/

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

attribute [local instance] Task.typeDecidable Task.typeFintype
open Cost

open VectorEntry
set_option maxHeartbeats 410000 in
theorem safe_install (main : GI.CFSG) (r : Reserve R e c u) (fee : ℕ) (hf : fee ≤ workFee j b)
    (S : Services R e hd (VectorEntry.extra R e) c w u a b m)
    (ok : VectorEntry.Correct S)
    (z : (jobs R e hd (VectorEntry.extra R e)).Job)
    (go : At R e hd (VectorEntry.extra R e) c w u z)
    (hz : eligible R e hd z) :
    closed (install main r fee hf S z go) := by
  intro f honest
  rcases z with v | v | v
  · dsimp only [install,Stages.extra,Wide.Action.widen,markedAction,charge,stageAction,Plan.action]
    apply safe_only
    exact only_orbit v go main r a fee (ordinaryRoom hf) (oneCall (m := m))
      (fun hs => (S.mark v go hs).price matchingRoom le_rfl) f
  · rcases v with ⟨g,F,he,ord,ext,it,hi,live,q,h⟩
    let v : Principal.Packet R e hd := ⟨g,F,he,ord,ext,it,hi,live,q,h⟩
    cases q with
    | compare z x y => exact ok.compare v z x y h go hz.1 f honest
    | probe z => exact ok.probe v z h go hz.1 f honest
    | preliminary b₀ a₀ ha =>
      dsimp only [install,Stages.extra,Wide.Action.widen,linearAction,charge,stageAction,Plan.action]
      apply safe_only
      exact only_history v b₀ a₀ ha h go main r a fee (ordinaryRoom hf) (oneCall (m := m))
        (fun hb hs => (S.panel v b₀ a₀ ha h go hb hs).price matchingRoom le_rfl) f
  · exact ok.rest v go hz f honest

end GI.LogSquared.Wide.Stages
end
