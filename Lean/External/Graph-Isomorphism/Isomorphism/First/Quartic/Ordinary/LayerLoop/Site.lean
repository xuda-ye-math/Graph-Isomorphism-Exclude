module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.LayerLoop.Wide
public import Isomorphism.First.Quartic.Ordinary.Regular.Visible.Packets

@[expose] public section

/-!
# The transcript of a visible ordinary site

Each semantic job is paired with its concrete input and reply, in
the same order as the actual structural computation.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Site

variable (a : Site)

def source : Layers.Source :=
  ⟨a.d,a.hd,regularVisible a.R a.y,a.y.job.encodeReply (a.stages.run a.answer),
    a.path.map fun q =>
      (visibleFormat.visibleInput a.j.measure q,visibleFormat.visibleOutput a.j.measure a.answer q)⟩

theorem source_size :
    a.source.wideSize = 2+a.d+(Scales.mk a.d).W+Timing.work a.d+(regularVisible a.R a.y).length+
      a.path.length+(tape a.source.log).length := by
  simp only [Layers.Source.wideSize,source,List.length_map]

end GI.Quartic.OrdinaryRAM.Regular.Site
