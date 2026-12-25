module

public import Isomorphism.First.Quartic.Ordinary.RowDialogue.Early
public import Isomorphism.First.Quartic.Ordinary.RowDialogue.Late
public import Isomorphism.First.Quartic.Ordinary.Comparisons.Decoders

@[expose] public section

/-!
# Uniform scripts for the three reached plan shapes

Specialize the abstract response functions to the exact exits of the
mixed ticket. The two late scripts are the same finite programs. They
use the respective direct or duplicated row frame carried in the root.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison

open GI.RAM GI.Faithful GI.Faithful.Ordinary

structure LocalScripts (k : ℕ) where
  early : Script
  late : Script
  first : ∀ (a : Site), FrameTable.Pointwise a.y.frame →
    ∀ w, early.Correct (Early.plan a w).dialogue k a.d
  direct : ∀ (a : Site), FrameTable.Pointwise a.y.frame →
    ∀ w, late.Correct (Late.direct a w).plan.dialogue k a.d
  copy : ∀ (a : Site), FrameTable.Pointwise a.y.frame →
    ∀ z w, late.Correct (Late.copy a z w).plan.dialogue k a.d

namespace Supported

def direct (a : Site) (hp : FrameTable.Pointwise a.y.frame)
    (w : GeneratorCoset (a.y.job.cover.group × a.y.job.cover.group)) : Supported :=
  ⟨Entry.base a hp w true,a.S.models,a.S.estimates⟩

def copy (a : Site) (hp : FrameTable.Pointwise a.y.frame)
    (z : GeneratorCoset a.y.frame.Fiber)
    (w : GeneratorCoset ((a.y.frame.originalPair z).cover.group ×
      (a.y.frame.originalPair z).cover.group)) : Supported :=
  ⟨Entry.copy a hp z w,a.S.models,a.S.estimates⟩

end Supported

theorem local_scripts (k : ℕ) : Nonempty (LocalScripts k) := by
  obtain ⟨s,hs⟩ := early_local k
  obtain ⟨t,ht⟩ := late_local k
  refine ⟨⟨s,t,?_,?_,?_⟩⟩
  · intro a hp w
    exact hs (Entry.base a hp w false) (fun q => (Early.exit a w q).branch.body.run a.f)
  · intro a hp w
    exact ht (Supported.direct a hp w)
      (fun q => ((Late.direct a w).exit q).branch.body.run a.f)
  intro a hp z w
  exact ht (Supported.copy a hp z w)
    (fun q => ((Late.copy a z w).exit q).branch.body.run a.f)

end GI.Quartic.OrdinaryRAM.Regular.Comparison

