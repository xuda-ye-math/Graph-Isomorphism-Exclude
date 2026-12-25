module

public import Isomorphism.LogSquared.RawRAM.Header

@[expose] public section

/-! # Packing and recovering the visible data of a short affine call -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.RawPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine (Site)
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary GI.RAM.First.Labels
open GI.LogSquared.Affine.Raw (Item Replies)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {α : Type} {Γ : Formula.Context α}

structure Data (Γ : Formula.Context α) (v : α → Site) (extra : α → Bits) : Prop where
  given : Given Γ (fun i => (v i).x)
  top : TopData Γ (fun i => (v i).x.F)
  size : Num Γ (fun i => ((v i).x.j.single (v i).x.hd).measure)
  lower : Word Γ (fun i => (v i).B.generatorBits)
  upper : Word Γ (fun i => (v i).U.generatorBits)
  pair : Word Γ (fun i => ((v i).x.j.single (v i).x.hd).pairBits (v i).e.pair)
  job : Word Γ (fun i => wire (v i).e.frame (v i).e.job)
  saved : Word Γ extra

variable {v : α → Site} {extra : α → Bits}

set_option maxHeartbeats 650000 in
theorem pack (h : Data Γ v extra) : Word Γ (fun i => fields (v i) (extra i)) := by
  have hp := writePair h.given.frame (writePair h.top.generators
    (writePair h.lower (writePair h.upper (writePair h.pair (writePair h.job h.saved)))))
  have hc := h.given.measure.put.append (h.top.degree.put.append hp)
  exact h.given.degree.put.append (h.size.put.append ((Num.const Γ 0).put.append hc))

theorem unpack (h : Word Γ (fun i => fields (v i) (extra i))) : Data Γ v extra := by
  obtain ⟨hd,h⟩ := readNat h
  obtain ⟨hs,h⟩ := readNat h
  obtain ⟨_,h⟩ := readNat h
  obtain ⟨hm,h⟩ := readNat h
  obtain ⟨hn,h⟩ := readNat h
  obtain ⟨hf,h⟩ := readPair h
  obtain ⟨ht,h⟩ := readPair h
  obtain ⟨hl,h⟩ := readPair h
  obtain ⟨hu,h⟩ := readPair h
  obtain ⟨hp,h⟩ := readPair h
  obtain ⟨hj,he⟩ := readPair h
  exact ⟨⟨hd,hm,hf⟩,⟨hn,ht⟩,hs,hl,hu,hp,hj,he⟩

theorem input_word (h : Data Γ v extra) {t : α → Bits} (ht : Word Γ t) :
    Word Γ (fun i => (start (v i) (extra i) (t i)).input) :=
  writePair (pack h) (writePair h.job ht)

end GI.LogSquared.Feedback.RawPlay
end
