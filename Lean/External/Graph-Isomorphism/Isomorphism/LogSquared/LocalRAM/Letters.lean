module

public import Isomorphism.LogSquared.LocalRAM.RowOrbits

@[expose] public section

/-!
# Reading the full alphabet before shortening

The catalogue bounds only the length of the displayed alphabet.
The order of an alternating group need not fit the scale. Only the
regular branch uses the order as its length.
-/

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

open GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
open GI.RAM.First.Quartic.Inflation.Affine.Height

namespace Symbols

variable {α : Type} {Γ : Formula.Context α} {x : α → Layers.Input}
    (h : Layers.Given Γ x) (hp : ∀ i, FrameTable.Pointwise (x i).F)
    (o : First.Quartic.Inflation.Affine.Height.Operations)
    (main : GI.CFSG) (scale : Num Γ (fun i => (Scales.mk (x i).d).P))

include h hp o main scale

theorem display (a : ∀ i, (x i).F.Axis)
    (hk : Num Γ (fun i => (a i).1.val)) (ht : Num Γ (fun i => (a i).2.val)) :
    Catalogue.Display Γ (fun i => catalogue (x i).F (a i)) := by
  obtain ⟨hn,hl⟩ := target_data h hp o a hk ht
  refine ⟨hn,hl,_,First.Cap.fixed_power scale
    (GI.Simple.sparseExponent (max 17408 ((2 * GI.CFSG.rootExponent) ^ 2)) 0),?_⟩
  intro i
  exact ((x i).F.alphabet (a i)).size main.aut.order ((x i).F.atom_embeds (a i))

theorem alphabet (a : ∀ i, (x i).F.Axis)
    (hk : Num Γ (fun i => (a i).1.val)) (ht : Num Γ (fun i => (a i).2.val)) :
    Num Γ (fun i => ((x i).F.alphabet (a i)).points.length) :=
  (display h hp o main scale a hk ht).size

theorem sizes (b : Bool) : Sizes Γ (fun i => (x i).F) b := by
  let n := fun i => (x i).F.positionCount b
  have h' := lift_given h n
  have hp' := fun z : Σ i, Fin (n i) => hp z.1
  have e := axes h' hp' o b
  have k := Num.finIndex Γ n
  exact ⟨count h hp o b,
    alphabet h' hp' o main (scale.liftFin n)
      (fun z => (((x z.1).F.positionNumber b).symm z.2).val)
      (e.slot Sigma.snd k) (e.part Sigma.snd k)⟩


end Symbols

end Bilateral
end GI.LogSquared.Wide.Wire
end
