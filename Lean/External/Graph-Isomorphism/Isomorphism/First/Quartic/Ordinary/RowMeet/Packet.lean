module

public import Isomorphism.First.Quartic.Ordinary.RowAgree.Receipt
public import Isomorphism.First.Quartic.Ordinary.RowPull.LateProbe
public import Isomorphism.First.Quartic.Ordinary.RowPull.LatePull

@[expose] public section

/-!
# Both ordinary inputs of a common comparison

Form the ordered relation list in the enlarged group. The two
representatives need not agree in the projected action. Each coset
is therefore saturated and packed separately.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Panel.Cuts

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.RAM.Quartic.Aligned.Common
open GI.Faithful GI.Faithful.Linked GI.Height.Alignment

variable {α : Type} {Γ : Formula.Context α} {p : α → Panel}
    [∀ i, DecidableEq (p i).G] [∀ i, Finite (p i).G]
    {T : ∀ i, (p i).x.Cuts} (h : Cuts Γ T)
include h

theorem relations :
    PermList Γ (fun i => (T i).relations.map (p i).x.permutation) := by
  let n := fun i => (List.finRange (p i).k).length
  have g := h.liftFin n
  have hx := Panel.index_value (Γ := Γ) (fun i => (p i).k)
  have hl := g.values (e := id) ⟨id,fun _ _ => rfl⟩ (fun z => Panel.atIndex z.2) hx
  have he := g.panel.embedded (fun z => Panel.atIndex z.2) hx
    (fun z => (T z.1).generators (Panel.atIndex z.2)) hl
  apply Word.congr (Panel.collect (fun i a => (((T i).generators a).map
    ((p i).x.P.embedAt a)).map (p i).x.permutation) h.panel.rows he)
  intro i
  simp only [Presented.Cuts.relations,Copies.relations,List.map_flatMap]
  rfl

variable (A B : ∀ i, GeneratorCoset (p i).G)
    (ha : Word Γ (fun i => Pullback.coset (p i).x.permutation ((A i).project (p i).x.P.lift)))
    (hb : Word Γ (fun i => Pullback.coset (p i).x.permutation ((B i).project (p i).x.P.lift)))
include ha hb

theorem packet {measure : α → ℕ} (hm : Num Γ measure) :
    Word Γ (fun i => (visibleUpper (measure i) ((T i).frame (A i) (B i))).input) := by
  have k := h.panel
  have ht := k.topDegree.put.append k.top_ambient
  have hl := h.relations
  have hw := Layers.Visible.writePacket (F := fun i => (T i).frame (A i) (B i))
    k.width k.key (fun i => (p i).x.numbered_clips) k.kernels k.ambient
    (k.compressed _ hl) (k.packed _ hl _ ha) (k.packed _ hl _ hb)
  exact hm.put.append ((Fields.frame_word ht).append hw)

end GI.Quartic.OrdinaryRAM.Regular.Rows.Panel.Cuts

