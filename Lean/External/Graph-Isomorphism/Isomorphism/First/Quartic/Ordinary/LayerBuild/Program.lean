module

public import Isomorphism.First.Quartic.Ordinary.LayerBuild.Dialogue
public import Isomorphism.First.Quartic.Ordinary.LayerRoute.Result

@[expose] public section

/-!
# Uniform program for the ordinary affine plan

The same leaf rule is used on both sides of every module cut. It receives
a copy of the original header, the current leaf packet, and the unconsumed
answer tape. A stopped request has exactly the bits of the first missing
question. A completed plan returns the clipped solution and the unused tail.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build

open GI.RAM GI.RAM.Formula

theorem program {k b : ℕ} (A : Solver k) (ha : Priced A b)
    (small : SmallProgram A) : Build A ha := by
  intro α Γ v f pre rem tail hv good split stop ht
  let z := fun i => dialogue (v i) (f i) (pre i) (rem i) (tail i)
  have ok := fun i => valid (v i) (f i) (pre i) (rem i) (tail i) A ha
    (good i) (split i) (stop i)
  have run := Stream.compute A ha z small (AtLeaf.effective (Route.replay k))
    ok (start_word hv ht)
  exact run.congr fun i => result (v i) (f i) (pre i) (rem i) (tail i) A ha

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
