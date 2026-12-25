module

public import Isomorphism.First.Quartic.Ordinary.RowMarks.Action
public import Isomorphism.First.Quartic.Ordinary.RowMarks.Interface

@[expose] public section

/-!
# Visible actions for both ordinary row stages

The degree cap and the pointwise invariant are sufficient to compute
all mark and position tables from a visible frame. They use the same
numbering as the mathematical projection of the row source.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Rows

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary

theorem projected_marks {d : ℕ} {j : Internal d} {F : Frame j}
    (x : F.RowSource) (b : Bool) (g : x.D) :
    F.numberedMarks b g.val = (x.projection b).points g := by
  ext k
  obtain ⟨p,rfl⟩ := (F.markNumber b).surjective k
  rw [F.numberedMarks_apply,x.point_apply]

theorem visible_marks (o : First.Quartic.Inflation.Affine.Height.Operations) : Marks where
  positionCount {_ _ b _} h _ _ hp := RowMarks.count h.given hp o b
  markCount {_ _ b _} h _ hw hp := (RowMarks.sizes h.given hp o hw b).markCount
  position {_ _ b _} h _ _ hp g hg :=
    RowMarks.positions h.given hp o (fun i => (g i).val) hg b
  mark {_ _ b x} h _ hw hp g hg :=
    Word.congr (RowMarks.marks h.given hp o hw (fun i => (g i).val) hg b)
      (fun i => congrArg (Codec.permutation _).put (projected_marks (x i).source b (g i)))
  markPosition {_ _ b _} h _ hw hp k hk :=
    (RowMarks.sizes h.given hp o hw b).parent k hk

end GI.Quartic.OrdinaryRAM.Regular.Rows
