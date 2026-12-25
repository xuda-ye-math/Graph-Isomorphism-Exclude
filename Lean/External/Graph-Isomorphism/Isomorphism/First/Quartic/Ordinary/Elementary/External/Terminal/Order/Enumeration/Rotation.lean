module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Indexed
public import GIMachine.First.Image.Conditional

@[expose] public section

/-!
# Reading an even permutation of one letter fiber

A triple of distinct sites acts by two swaps. A repeated site gives
the identity. Keeping these entries preserves the order of the
presentation even on fibers with fewer than three points.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM.Header

open Formula Image GI.RAM.Quartic.Spectral GI.Faithful
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {e : β → α} {x : α → Cell}

abbrev turn (x : Cell) (z : x.X) (a b c : line x z) :=
  x.Y.evenAt (x.Y.color z) (GI.Position.Batches.Mixed.Roster.cycle a b c)

theorem turned (x : Cell) (z : x.X) (a b c : line x z) :
    (turn x z a b c).val.outer =
      if a.val ≠ b.val ∧ a.val ≠ c.val ∧ b.val ≠ c.val then
        Equiv.swap a.val b.val * Equiv.swap a.val c.val else 1 := by
  change Equiv.Perm.ofSubtype (p := fun t => t ∈ x.Y.fiber (x.Y.color z))
    (GI.Position.Batches.Mixed.Roster.cycle a b c).val = _
  rw [GI.Position.Batches.Mixed.Roster.cycle]
  simp only [ne_eq,Subtype.val_inj]
  split
  · exact (map_mul _ (Equiv.swap a b) (Equiv.swap a c)).trans
      (congrArg₂ (· * ·) (Equiv.Perm.ofSubtype_swap_eq a b) (Equiv.Perm.ofSubtype_swap_eq a c))
  exact map_one _

theorem Access.rotation (h : Access Γ x) (z : ∀ i, (x i).X)
    (a b c : ∀ i, line (x i) (z i))
    (ha : Site Γ x (fun i => (a i).val)) (hb : Site Γ x (fun i => (b i).val))
    (hc : Site Γ x (fun i => (c i).val)) :
    Motion Γ x (fun i => turn (x i) (z i) (a i) (b i) (c i)) where
  outer := by
    intro β Δ e inc t ht
    have test := bit_and (bit_not (sameSite ha hb))
      (bit_and (bit_not (sameSite ha hc)) (bit_not (sameSite hb hc)))
    have moved := exchange _ _ _ (ha.weaken inc) (hb.weaken inc)
      (exchange _ _ _ (ha.weaken inc) (hc.weaken inc) ht)
    apply site.mpr
    apply ((test.weaken inc).iteEq (Num.const _ 1) (site.mp moved) (site.mp ht)).congr
    intro j
    simp only [turned,bit_eq,Function.comp_apply,ne_eq]
    split_ifs <;> rfl
  base inc t ht := h.unit inc t ht

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM.Header
