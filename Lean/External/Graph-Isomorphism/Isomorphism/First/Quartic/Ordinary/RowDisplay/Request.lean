module

public import Isomorphism.First.Quartic.Ordinary.RowDisplay.Compressed
public import Isomorphism.First.Quartic.Ordinary.RowDisplay.Key
public import Isomorphism.First.Quartic.Ordinary.Comparisons.Pointwise
public import Isomorphism.First.Quartic.Ordinary.LayerFrame.Direct
public import Isomorphism.First.Quartic.Ordinary.Regular.Visible.Packets

@[expose] public section

/-!
# Emitting a projected ordinary request from the enlarged domain

These formulas emit the measured visible frame with its own top list,
owner key, installed vector and four compressed payload lists. The
kernel and ambient tables do not depend on the chosen relation list.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Panel.Known

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Linked GI.RAM.ShortRead
open GI.RAM.Quartic.Aligned.Common

variable {α : Type} {Γ : Formula.Context α} {p : α → Panel} (h : Known Γ p)
    {measure : α → ℕ} (hm : Num Γ measure)
    (z : ∀ i, GeneratorCoset (p i).x.P.hull)
    (hz : Word Γ (fun i => Pullback.coset (p i).x.permutation (z i)))

include h hm hz

theorem early_request :
    Word Γ (fun i => (visibleUpper (measure i) ((p i).x.frame (z i))).input) := by
  have ht := h.topDegree.put.append h.top_ambient
  have hw := Layers.Visible.writePacket (F := fun i => (p i).x.frame (z i))
    h.width h.key (fun i => (p i).x.numbered_clips) h.kernels h.ambient
    (h.compressed _ h.relations) (h.packed _ h.relations z hz)
    (h.packed _ h.relations _ h.old)
  exact hm.put.append ((Fields.frame_word ht).append hw)

theorem late_request [∀ i, Finite (p i).G] {Φ : α → ℝ}
    (L : ∀ i, (p i).x.Late (Φ i))
    (hl : PermList Γ (fun i => (L i).relations.map (p i).x.permutation)) :
    Word Γ (fun i => (visibleUpper (measure i) ((L i).frame (z i))).input) := by
  have ht := h.topDegree.put.append h.top_ambient
  have hw := Layers.Visible.writePacket (F := fun i => (L i).frame (z i))
    h.width h.key (fun i => (p i).x.numbered_clips) h.kernels h.ambient
    (h.compressed _ hl) (h.packed _ hl z hz) (h.packed _ hl _ h.old)
  exact hm.put.append ((Fields.frame_word ht).append hw)

end GI.Quartic.OrdinaryRAM.Regular.Rows.Panel.Known

