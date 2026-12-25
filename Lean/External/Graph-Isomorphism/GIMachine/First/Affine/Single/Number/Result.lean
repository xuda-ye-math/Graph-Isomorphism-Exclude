module

public import GIMachine.First.Affine.Single.Number.Layer
public import GIMachine.First.Affine.Single.Interface

@[expose] public section

/-!
# Computing a fully active numbered marking

The point count multiplies the two dimensions of a factor table.
The row contributes no additional data to this marking.
-/

namespace GI.RAM.First.Affine.Single

open Formula

set_option maxHeartbeats 600000 in
theorem number : NumberComputer where
  run {α} {Γ} z hz {a} hs ho {n} τ hb p g hg := by
    have m := Chart.count Number.orbit z hz
    refine ⟨m.mul ho,m,Number.parent_num z ho,?_,Number.move_num z hz hs ho g hg⟩
    exact (Num.const _ 1).congr (fun _ => (Image.bit_true (Finset.mem_univ _)).symm)

end GI.RAM.First.Affine.Single
