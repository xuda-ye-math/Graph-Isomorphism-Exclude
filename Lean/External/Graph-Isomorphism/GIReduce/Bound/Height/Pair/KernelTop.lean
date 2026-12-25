module

public import GIReduce.Bound.Height.Pair.Drop

@[expose] public section

/-!
# Preserving an exact top presentation

When the supplied auxiliary top action has exactly the frame
kernel, so do both upper frames. In this case the numbered
permutation image presents the top quotient itself.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Layer

variable {d : ℕ} {j : Internal d} (F : Frame j) (B : Slice j.base) (h : F.Bundled B)
    (z : GeneratorCoset F.Fiber) (ht : F.kernel ≤ F.top.ker)

include ht

theorem pairedTop_full : F.pairedKernel ≤ F.pairedTop.ker :=
  fun g hg => ht ((F.pairedKernel_left g).mp hg)

theorem pairedTop_ker : F.pairedTop.ker = F.pairedKernel :=
  le_antisymm F.paired_via (F.pairedTop_full ht)

theorem upper_top_kernel : (F.upperFrame B h).top.ker = (F.upperFrame B h).kernel :=
  le_antisymm F.via ht

theorem paired_top_kernel :
    (F.pairedFrame B h z).top.ker = (F.pairedFrame B h z).kernel :=
  F.pairedTop_ker ht

end GI.Faithful.Ordinary.Frame
