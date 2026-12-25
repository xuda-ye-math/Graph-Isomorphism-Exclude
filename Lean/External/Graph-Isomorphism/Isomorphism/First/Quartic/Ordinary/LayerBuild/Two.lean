module

public import Isomorphism.First.Quartic.Ordinary.LayerBuild.Request
public import GIMachine.Quartic.Affine.Probe.Result
public import GIReduce.Bound.Ordinary.Elementary.Two

@[expose] public section

/-!
# The two-element branch on the original input packet

The probe receives the permutation numbering of the request, not a
freshly chosen ordering of the cover. Its leading tag is always zero.
Dropping this single bit leaves exactly the required reply word.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.HeaderScale machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build

open GI.RAM GI.RAM.Formula GI.Faithful.Inflated
open GI.RAM.First.Quartic.Inflation.Affine

theorem two : SmallProgram (fun d _ => Two.solver d) := by
  intro α Γ f h
  obtain ⟨_,_,_,_,data,_⟩ := Request.read (fun i => (f i).r) h
  have probe := Probe.computes data (fun i => view (f i).r.M (f i).r.ordered)
    (Num.const Γ 2)
  apply (probe.drop (Num.const Γ 1)).congr
  intro i
  have he := Two.completed (f i).r.x ((f i).r.h.fits (f i).small)
  erw [he]
  rfl

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
