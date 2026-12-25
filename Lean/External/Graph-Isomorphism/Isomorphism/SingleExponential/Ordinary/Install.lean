module

public import Isomorphism.SingleExponential.Ordinary.Implementation
public import Isomorphism.SingleExponential.Affine.Install

@[expose] public section

/-!
# Graph isomorphism from a physical auxiliary span solver

The replay program, correctness and the bound on the adaptive calls
all refer to the short solver at the same public rule index.
-/

namespace GI.SingleExponential

open GI.Quartic.Model.Reduced.Installed (base)
open GI.RAM.Auxiliary.SingleExponential (Solver Physical)

theorem of_physical_auxiliary (main : GI.CFSG.Factors) (aux : Solver) (physical : Physical aux) :
    UniformSingleExponentialGI := by
  let := GI.Vector.Affine.Frame.Chief.shortCells aux
  have hk : 42 ≤ GI.Enumeration.Table.reserve := by
    unfold GI.Enumeration.Table.reserve
    omega
  exact of_ordinary_auxiliary (c := Frames.chartRules base 0) main aux physical hk
    (fun _ hd => Frames.installed main aux base 0 hd)
    (Frames.shortReplay main aux physical)
    (fun _ hd => Frames.installed_correct main aux base 0 hd)
    (fun _ hd => Frames.installed_priced main aux base 0 hd)

end GI.SingleExponential
