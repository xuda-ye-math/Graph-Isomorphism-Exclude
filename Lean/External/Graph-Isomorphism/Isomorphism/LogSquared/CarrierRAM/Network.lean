module

public import Isomorphism.LogSquared.CarrierRAM.Stage

@[expose] public section

/-! # The auxiliary length estimates hold before applying any clipping -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry.Carrier
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open Track
variable {d e : ℕ} {j : Internal d} {R : Frame j}

open GI.Quartic.Large.Linear GI.Quartic.OrdinaryRAM
open Jobs.Visible.Limits
open GI.RAM GI.RAM.Formula

open GI.Faithful.Ordinary.Elementary GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
open scoped IsMulCommutative GI.Faithful.Layer.Slice
attribute [local instance] Task.finiteImage Task.typeDecidable Task.typeFintype
variable {hd : 5 ≤ d}

open Cost
variable {u w a b m : ℕ} {c : Rules}

set_option maxHeartbeats 880000 in
theorem at_stage (main : GI.CFSG) (r : Reserve R e c u) (fee : ℕ) (hf : fee ≤ workFee j b)
    (S : Stages.Services R e hd (extra R e) c w u a b m)
    (z : (jobs R e hd).Job) (go : Stages.At R e hd (extra R e) c w u z)
    (f : Inputs R c w u) (hz : eligible R e hd z)
    (valid : (jobs R e hd).Good z ((Stages.install main r fee hf S z go).body.run f)) :
    Within (Cost.extent j e) (atJob z) ((Stages.install main r fee hf S z go).body.run f) := by
  rcases z with v | v | v | v
  · dsimp only [Stages.install,Stages.extra,Wide.Action.widen,atJob]
    apply marked_within main
  · rcases v with ⟨g,F,he,ord,ext,it,hi,live,q,h⟩
    let v : Wide.Principal.Packet R e hd := ⟨g,F,he,ord,ext,it,hi,live,q,h⟩
    cases q with
    | compare z x y => exact comparison main v z x y h hz.1 _ valid
    | probe z => exact probe main v z h hz.1 _ valid
    | preliminary b₀ a₀ ha =>
      dsimp only [Stages.install,Stages.extra,Wide.Action.widen,atJob]
      exact principal_within v b₀ a₀ ha h go fee _ f
  · exact child_within main v _ valid
  · exact attach_within main v _ (valid hz.2)

end GI.LogSquared.Wide.VectorEntry.Carrier
end
