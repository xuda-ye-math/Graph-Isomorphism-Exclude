module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Cases
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Ordered.History

@[expose] public section

/-!
# Installing a common homogeneous player

The auxiliary packet kind has only one vector tag. Inspection of the
semantic address shows that exactly the three preceding cases can
appear with that tag. The same live homogeneous player therefore
supplies the vector part of the installed controller.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

namespace Serves

variable {a : Invocation U} {ok : Regular.Layers.Source → Prop} (h : Serves a ok)

include h

theorem dispatch (z : a.X.Job) (hz : a.reached z) (live : Visible.live z)
    (tag : (packetAt z).kind = .vector)
    (order : Prepared.orderedJob a.R t e hd k z) :
    Visible.Displays a.P a.f z (a.auxStep z) ok := by
  rcases z with (⟨⟨u,F,he,scope,x,hx,w⟩,path⟩|y)|(y|y)
  · let L : First a.R t hd k := ⟨u,F,he,scope,x,hx⟩
    cases w with
    | compare i s r => exact h.compare L i s r path hz live
    | probe i => exact h.probe L i path hz
    | preliminary => cases tag
  · cases tag
  · exact h.recursive y hz order.2
  cases tag

end Serves

end GI.Quartic.Large.Linear.Jobs.VectorRAM


namespace GI.Quartic.Model.Reduced.Installed

open GI.Quartic.OrdinaryRAM GI.Quartic.Large.Linear.Jobs

variable (main : GI.CFSG.Factors)

theorem vector_of_service {ok : Regular.Layers.Source → Prop} (play : Visible.Plays ok)
    (service : ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)),
      VectorRAM.Serves a ok) : ScriptFor main .vector :=
  ⟨ok,play,fun d hd a z hz live tag => (service d hd a).dispatch z hz live tag
    (a.reached_order (vector_order main a) z hz)⟩

end GI.Quartic.Model.Reduced.Installed
