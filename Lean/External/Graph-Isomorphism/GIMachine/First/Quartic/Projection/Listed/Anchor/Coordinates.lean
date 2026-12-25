module

public import GIMachine.First.Wreath.Coordinates
public import GIMachine.First.Scan.Permutations
public import GIMachine.First.Image.Conditional
public import GIMachine.First.Affine.Chart.Seed.Prune
public import GIMachine.First.Quartic.Projection.Listed.Model

@[expose] public section

/-!
# Reading anchor coordinates from the numbered source

The first part of a numbered permutation contains its action on the
blocks. The right action follows the inverse block permutation. For a
given destination block, its local entry is read on the inverse image of
that block, with the offset of the destination removed.
-/

namespace GI.RAM.QuarticProjection.Listed.Anchor

open GI.Faithful GI.Position.Batches
open Formula First First.Image First.Affine.Chart

variable {α : Type} {Γ : Context α} {G : α → Type} [∀ a, Group (G a)]
    {d s q : α → ℕ} (R : ∀ a, Numbered (d a) (s a) (G a))
    (g : ∀ a, Wreath (G a) (Fin (q a))) (i : ∀ a, Fin (q a))
    (hq : Num Γ q) (hs : Num Γ s) (hi : Num Γ (fun a => (i a).val))
    (hg : Scan.Table Γ (fun a => Blocks.number (R a) (q a) (g a)))

include hq hs hi hg in
theorem inverse_slot : Num Γ (fun a => ((g a).outer⁻¹ (i a)).val) := by
  have inv := hg.inv (hq.add (hq.mul hs))
  apply (inv.apply (j := fun a => Blocks.top (s a) (i a)) hi).congr
  intro a
  rw [← map_inv,Blocks.number_top,Wreath.inv_outer,Blocks.top_val]

include hq hs hi hg in
theorem local_table :
    Scan.Table Γ (fun a => (R a).action ((g a).base (i a))) := by
  let src := fun a => (g a).outer⁻¹ (i a)
  have hx := inverse_slot R g i hq hs hi hg
  have point : Num (Γ.bindFin s) (fun z => (Blocks.point (src z.1) z.2).val) :=
    ((hq.liftFin s).add (((hs.mul hx).liftFin s).add (Num.finIndex Γ s))).congr
      fun z => (Blocks.point_val ..).symm
  have image := (hg.liftFin s).apply (j := fun z => Blocks.point (src z.1) z.2) point
  apply Scan.table hs
  apply (image.sub ((hq.add (hs.mul hi)).liftFin s)).congr
  rintro ⟨a,j⟩
  have h : (g a).outer (src a) = i a := (g a).outer.apply_symm_apply _
  rw [Blocks.number_point,h,Blocks.point_val,← Nat.add_assoc,Nat.add_sub_cancel_left]

end GI.RAM.QuarticProjection.Listed.Anchor
