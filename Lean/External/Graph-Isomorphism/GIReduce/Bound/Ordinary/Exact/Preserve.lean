module

public import GIReduce.Bound.Ordinary.Exact.Solver
public import GIReduce.Bound.Height.Pair.KernelTop

@[expose] public section

/-!
# Exact top kernels through upper intersections

The direct and paired quotients retain the numbered top and the
specified top kernel, for any union of local denominator factors.
-/

namespace GI.Faithful.Ordinary.Frame.Exact

open GI.Faithful.Layer

variable {d : ℕ} {j : Internal d} {F : Frame j} (he : F.Exact) (B : Slice j.base)
    (h : F.Bundled B) (z : GeneratorCoset F.Fiber)

include he

theorem upper : (F.upperFrame B h).Exact := F.upper_top_kernel B h (Eq.ge he)

theorem paired : (F.pairedFrame B h z).Exact := F.paired_top_kernel B h z (Eq.ge he)

theorem direct : F.direct.Exact := he.upper _ _

theorem double : (F.paired z).Exact := he.paired _ _ z

end GI.Faithful.Ordinary.Frame.Exact
