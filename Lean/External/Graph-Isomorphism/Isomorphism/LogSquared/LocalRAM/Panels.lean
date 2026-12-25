module

public import Isomorphism.LogSquared.LocalRAM.Retention

@[expose] public section

/-! # From the regular tag computation to both visible row presentations -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

namespace Bilateral

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.LogSquared.Feedback

open GI.Quartic.OrdinaryRAM
open GI.RAM.Quartic.Aligned.Common

variable {α : Type} {Γ : Formula.Context α} {x : α → Row}

open GI.Quartic.OrdinaryRAM.Regular
open GI.Tables

namespace Visible

variable (v : Visible Γ x)
include v

variable (main : GI.CFSG) (scale : Num Γ (fun i => (Scales.mk (x i).u.d).P))

include main scale

theorem earlyBasis (tag : TagIndex) : Row.ShortBasis Γ x := by
  let n := fun i => (x i).u.F.markCount false
  have w := v.weaken (e := @Sigma.fst α (fun i => Fin (n i))) (Δ := Γ.bindFin n)
    ⟨some,fun _ _ => rfl⟩
  apply v.shortBasis main scale
  refine w.keep main (scale.liftFin n) tag false
    (fun z => ((x z.1).u.F.markNumber false).symm z.2) ?_
  simp only [Equiv.apply_symm_apply]
  exact Num.finIndex Γ n

end Visible

end Bilateral
end GI.LogSquared.Wide.Wire
end
