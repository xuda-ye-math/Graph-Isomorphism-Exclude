module

public import Isomorphism.First.Quartic.Ordinary.RowMarks.Projection
public import Isomorphism.First.Quartic.Ordinary.RowMarks.KernelTest

@[expose] public section

/-!
# Testing the moved position with visible permutations

Both the source kernel and the target images are computed inside
the same witness. Conjugation acts on the cover, so the target need
not use the same point numbering as the source.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary
open GI.RAM.First.Quartic.Inflation.Affine.Height

section

variable {d : ℕ} {j : Internal d} (F : Frame j) (g : j.cover.group)

theorem total_conjugate (u : F.Total) :
    (total F).act (MulAut.conjNormal g u) =
      g.val * (total F).act u * g.val⁻¹ := by
  rw [total_act,total_act]
  rfl

theorem transported_map (a : F.Axis) :
    (transported F g a).map (total F).act =
      ((testList F a).map (total F).act).map (fun u => g.val * u * g.val⁻¹) := by
  unfold transported
  erw [List.map_map,List.map_map]
  exact List.map_congr_left (fun u _ => total_conjugate F g u)

end

variable {α : Type} {Γ : Formula.Context α} {x : α → Layers.Input}
    (h : Layers.Given Γ x) (hp : ∀ i, FrameTable.Pointwise (x i).F)
    (o : First.Quartic.Inflation.Affine.Height.Operations)
    (g : ∀ i, (x i).j.cover.group) (hg : Scan.Table Γ (fun i => (g i).val))
    (a : ∀ i, (x i).F.Axis)
    (hk : Num Γ (fun i => (a i).1.val)) (ht : Num Γ (fun i => (a i).2.val))

include h hp o hg hk ht

theorem conjugate_data :
    Shown Γ (fun i => total (x i).F) (fun i => transported (x i).F (g i) (a i)) := by
  have h₁ := test_data h hp o a hk ht
  exact Word.congr (PermList.conjugates h₁ hg h.size) (fun i =>
    congrArg (Codec.permutation _).list.put (transported_map (x i).F (g i) (a i)).symm)

theorem test_move (y : ∀ i, (x i).F.Axis)
    (hy : Num Γ (fun i => (y i).1.val)) (hl : Num Γ (fun i => (y i).2.val)) :
    Num Γ (fun i => bit ((x i).F.axisMove (g i) (a i) = y i)) := by
  have hw := witness_data h hp o (fun i => (a i).1.pos)
  have ht' := conjugate_data h hp o g hg a hk ht
  have hy' := simple_data h hp o y hy hl
  have e := hy'.transfer (fun i => generated (x i).F) h.size hw
    (fun i => transported (x i).F (g i) (a i)) ht'
  exact (Atom.Grow.isTrivial e hy'.degree).congr (fun i =>
    congrArg bit (propext (test_eq (x i).F (g i) (a i) (y i))))

end GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
