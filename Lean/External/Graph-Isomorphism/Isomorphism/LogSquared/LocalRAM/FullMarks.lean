module

public import Isomorphism.LogSquared.LocalRAM.LetterMove

@[expose] public section

/-!
# Transport on the full mark numbering

The position determines the destination alphabet. Move the local
letter there, then use the original inverse numbering for the pair.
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
    (b : Bool)

include h hp o main scale hg

theorem image_index (p : ∀ i, (x i).F.Mark b)
    (hk : Num Γ (fun i => ((x i).F.positionNumber b (p i).1).val))
    (hu : Num Γ (fun i => (p i).2.val)) :
    Num Γ (fun i => ((x i).F.markNumber b ((x i).F.marked b (g i) (p i))).val) := by
  let F := fun i => (x i).F
  let k := fun i => (F i).positionNumber b (p i).1
  let y := fun i => (F i).activeSlots b (g i) (p i).1
  have hy : Num Γ (fun i => ((F i).positionNumber b (y i)).val) :=
    (position_at h hp o g hg b k hk).congr
      (fun i => congrArg Fin.val ((F i).numberedPositions_apply b (g i) (p i).1))
  have e := axes h hp o b
  obtain ⟨ha,ht⟩ := e.indices (fun i => (p i).1) hk
  obtain ⟨hd,hs⟩ := e.indices y hy
  exact (sizes h hp o main scale b).index (fun i => (F i).marked b (g i) (p i)) hy
    (transport_letter h hp o main scale g hg (fun i => (p i).1.val) ha ht hd hs (fun i => (p i).2) hu)

theorem mark_at (k : ∀ i, Fin ((x i).F.markCount b)) (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => ((x i).F.numberedMarks b (g i) (k i)).val) := by
  let p := fun i => ((x i).F.markNumber b).symm (k i)
  have r := sizes h hp o main scale b
  apply (image_index h hp o main scale g hg b p (r.parent k hk) (r.letter k hk)).congr
  intro i
  rw [← (x i).F.numberedMarks_apply,show (x i).F.markNumber b (p i) = k i from
    ((x i).F.markNumber b).apply_symm_apply _]

theorem marks : Scan.Table Γ (fun i => (x i).F.numberedMarks b (g i)) := by
  let n := fun i => (x i).F.markCount b
  exact Scan.table (sizes h hp o main scale b).markCount
    (mark_at (lift_given h n) (fun z => hp z.1) o main (scale.liftFin n) (fun z => g z.1)
      (hg.liftFin n) b Sigma.snd (Num.finIndex Γ n))


end Symbols

end Bilateral
end GI.LogSquared.Wide.Wire
end
