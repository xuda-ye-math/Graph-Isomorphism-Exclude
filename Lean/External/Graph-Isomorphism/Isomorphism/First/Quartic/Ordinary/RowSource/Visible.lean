module

public import Isomorphism.First.Quartic.Ordinary.RowSource.Top
public import Isomorphism.First.Quartic.Ordinary.RowSource.Stage
public import Isomorphism.First.Quartic.Ordinary.Regular.Visible.Packets

@[expose] public section

/-!
# Reading the additional top field of a row request

The projection list is an independent field. Removing it leaves the
ordinary comparison input, so the pair decoder and the filtering
formulas are shared between the two representations.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.RAM.Quartic.Aligned.Common

variable {α : Type} {Γ : Formula.Context α} {b : Bool} {x : α → Instance b}

def Instance.visible (z : Instance b) := VisibleRows.input z.measure z.w z.F

theorem unpack (h : Word Γ (fun i => (x i).visible)) :
    Word Γ (fun i => (x i).wire) ∧ Layers.TopData Γ (fun i => (x i).F) := by
  obtain ⟨hs,hw⟩ := Fields.split
    (w := fun i => Codec.nat.put (x i).measure ++ visiblePacket (x i).F)
    (tail := fun i => (x i).layer.pair (x i).w) h
  obtain ⟨hm,hf⟩ := Labels.readNat hs
  obtain ⟨ht,hp⟩ := Fields.split (w := fun i => topData (x i).F)
    (tail := fun i => packet (x i).F) hf
  exact ⟨(Fields.frame_word (hm.put.append hp)).append hw,Layers.TopData.read (F := fun i => (x i).F) ht⟩

theorem parseVisible (hd : Num Γ (fun i => (x i).d)) (h : Word Γ (fun i => (x i).visible)) :
    Parsed Γ x ∧ Layers.TopData Γ (fun i => (x i).F) :=
  let r := unpack h
  ⟨parse hd r.1,r.2⟩

theorem Data.readVisibleOfSlice (hd : Num Γ (fun i => (x i).d))
    (h : Word Γ (fun i => (x i).visible))
    (hs : Word Γ (fun i => (x i).s.slice.generatorBits)) :
    Data Γ x ∧ Layers.TopData Γ (fun i => (x i).F) :=
  let r := parseVisible hd h
  ⟨r.1.build hs,r.2⟩

end GI.Quartic.OrdinaryRAM.Regular.Rows
