module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Host.Dispatch

@[expose] public section

/-!
# Only two mixed addresses carry the chart tag
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Tasks GI.Height GI.Quartic.Large.Linear.Engine
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Quartic.OrdinaryRAM

open GI.Quartic.OrdinaryRAM.Regular

open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open GI.Bound GI.Abelian.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype


namespace Host

open GI.Quartic.Large.Linear.Jobs.Visible (Displays)

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}
    (I : Inputs R t e hd k (GI.Faithful.Ordinary.Frame.Quartic.fullAttachments R t e))
    (P : Plan R t e hd k) (f : R.ShortAnswers t.rules)
    (ready : (extraJobs R t e hd k).Job → Prop)
    (ok : Source → Prop)

theorem both
    (principal : ∀ (L : First R t hd k) (b : L.Saved) (y : L.Chart) (hy : L.fits y)
      (h : L.reached (e := e) (.preliminary b y hy)),
      let z := atFirst L (.preliminary b y hy) h
      ready z → Displays P f z (L.chart _ (I.principal L) b y hy h (P.recall (.inr z))) ok)
    (orbit : ∀ o : Orbit.Job R t e hd k,
      let z : (extraJobs R t e hd k).Job := .inl (.inr o)
      ready z → Displays P f z (Orbit.route _ o (I.orbit o) (P.recall (.inr z))) ok)
    (z : (extraJobs R t e hd k).Job) (hz : ready z) (tag : (packetAt z).kind = .chart) :
    Displays P f z (I.run z (P.recall (.inr z))) ok := by
  rcases z with (⟨⟨u,F,he,scope,x,hx,w⟩,path⟩|o)|(a|a)
  · let L : First R t hd k := ⟨u,F,he,scope,x,hx⟩
    cases w with
    | compare a s t => exact nomatch (show Kind.vector = .chart from tag)
    | probe a => exact nomatch (show Kind.vector = .chart from tag)
    | preliminary b y hy => exact principal L b y hy path hz
  · exact orbit o hz
  · exact nomatch (show Kind.vector = .chart from tag)
  · exact nomatch (show Kind.attachment = .chart from tag)

end Host
end GI.Quartic.Large.Linear.Jobs.ChartRAM
