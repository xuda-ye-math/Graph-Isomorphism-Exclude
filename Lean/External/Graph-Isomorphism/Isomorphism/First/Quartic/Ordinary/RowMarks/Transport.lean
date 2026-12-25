module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.RowMarks.Images

@[expose] public section

/-!
# Transport between independently numbered local alphabets

Conjugate source generators and read the image of each sampled source element
by paired lifting. Both catalogues retain their own numbering, even
when their generator orders are unrelated.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary
open GI.RAM.First.Quartic.Inflation.Affine.Height

variable {α : Type} {Γ : Formula.Context α} {x : α → Layers.Input}
    (h : Layers.Given Γ x) (hp : ∀ i, FrameTable.Pointwise (x i).F)
    (o : First.Quartic.Inflation.Affine.Height.Operations)
    (hw : Num Γ (fun i => Timing.work (x i).d))
    (g : ∀ i, (x i).j.cover.group) (hg : Scan.Table Γ (fun i => (g i).val))

include h hp o hg

theorem moved_data (hm : ∀ i, 0 < (x i).F.m) :
    Shown Γ (fun i => total (x i).F) (fun i => moved_generators (x i).F (g i)) := by
  have h₁ := witness_data h hp o hm
  exact Word.congr (PermList.conjugates h₁ hg h.size) (fun i =>
    congrArg (Codec.permutation _).list.put (gen_conjugates (x i).F (g i)).symm)

variable (a : ∀ i, (x i).F.Axis)
    (hk : Num Γ (fun i => (a i).1.val)) (ht : Num Γ (fun i => (a i).2.val))
    (hy : Num Γ (fun i => ((x i).F.axisMove (g i) (a i)).1.val))
    (hl : Num Γ (fun i => ((x i).F.axisMove (g i) (a i)).2.val))

include hw hk ht hy hl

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
  have ht' := e'.transfer (fun i => generated (F i)) h.size (witness_data h hp o hm)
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
    (catalogue_data h hp o hw a hk ht).samples

theorem transport_letter (u : ∀ i, ((x i).F.alphabet (a i)).Index)
    (hu : Num Γ (fun i => (u i).val)) :
    Num Γ (fun i => (((x i).F.alphabet (a i)).transport
      ((x i).F.alphabet ((x i).F.axisMove (g i) (a i))) ((x i).F.axisIso (g i) (a i)) (u i)).val) :=
  (catalogue_data h hp o hw a hk ht).transport
    (catalogue_data h hp o hw (fun i => (x i).F.axisMove (g i) (a i)) hy hl)
    (fun i => (x i).F.axisIso (g i) (a i))
    (transported_samples h hp o hw g hg a hk ht hy hl) u hu

end GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
