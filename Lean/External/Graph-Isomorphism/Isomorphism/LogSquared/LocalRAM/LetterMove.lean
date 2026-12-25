module

public import Isomorphism.LogSquared.LocalRAM.Letters

@[expose] public section

/-!
# Transporting letters with a display at the root scale

Use the paired lift on the two images of the same source generators.
Moving the samples requires no listing of an alternating factor.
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
    (g : ∀ i, (x i).j.cover.group) (hg : Scan.Table Γ (fun i => (g i).val))

include h hp o hg main scale

variable (a : ∀ i, (x i).F.Axis)
    (hk : Num Γ (fun i => (a i).1.val)) (ht : Num Γ (fun i => (a i).2.val))
    (hy : Num Γ (fun i => ((x i).F.axisMove (g i) (a i)).1.val))
    (hl : Num Γ (fun i => ((x i).F.axisMove (g i) (a i)).2.val))

include hk ht hy hl

theorem transported_samples :
    PermList Γ (fun i => (catalogue (x i).F (a i)).samples.map
      (fun t => (model (x i).F ((x i).F.axisMove (g i) (a i))).act
        ((x i).F.axisIso (g i) (a i) t))) := by
  let F := fun i => (x i).F
  let b := fun i => (F i).axisMove (g i) (a i)
  have e := simple_data h hp o a hk ht
  have e' := simple_data h hp o b hy hl
  have hm := fun i => (a i).1.pos
  have hg' := moved_data h hp o g hg hm
  have ht' := e'.transfer (fun i => RowMarks.generated (F i)) h.size (witness_data h hp o hm)
    (fun i => moved_generators (F i) (g i)) hg'
  exact Atom.Lift.transfer (G := fun i => (F i).Atom (a i))
    (fun i => (model (F i) (a i)).act) (fun i => moved_action (F i) (a i) (g i))
    (fun i => (model (F i) (a i)).faithful) (fun i => image_roots (F i) (a i))
    (fun i => (catalogue (F i) (a i)).samples) (fun i => image_generated (F i) (a i))
    e.degree e'.degree
    (Word.congr e.images (fun i =>
      congrArg (Codec.permutation _).list.put (source_map (F i) (a i)).symm))
    (Word.congr ht' (fun i =>
      congrArg (Codec.permutation _).list.put (moved_map (F i) (a i) (g i)).symm))
    (display h hp o main scale a hk ht).samples

theorem transport_letter (u : ∀ i, ((x i).F.alphabet (a i)).Index)
    (hu : Num Γ (fun i => (u i).val)) :
    Num Γ (fun i => (((x i).F.alphabet (a i)).transport
      ((x i).F.alphabet ((x i).F.axisMove (g i) (a i))) ((x i).F.axisIso (g i) (a i)) (u i)).val) :=
  (display h hp o main scale a hk ht).transport
    (display h hp o main scale (fun i => (x i).F.axisMove (g i) (a i)) hy hl)
    (fun i => (x i).F.axisIso (g i) (a i))
    (transported_samples h hp o main scale g hg a hk ht hy hl) u hu


end Symbols

end Bilateral
end GI.LogSquared.Wide.Wire
end
