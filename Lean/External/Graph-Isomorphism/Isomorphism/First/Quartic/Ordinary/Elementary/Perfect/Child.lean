module

public import Isomorphism.First.Quartic.Ordinary.RowLayer.Numbering
public import GIMachine.First.Image.Locate

@[expose] public section

/-!
# Reading the chosen child of an orbit

The numbering of blocks follows the last occurrences of their labels.
The representative inside each block is its first point in the original
ordering. This distinction matters when recovering the ordered frame.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Orbits

open GI.RAM GI.RAM.Formula GI.RAM.First.Image

theorem System.child_min (z : System) (a : Fin z.L.count) (i : Fin z.n)
    (hi : z.L.layer.parent i = a) : (z.L.child a).val ≤ i.val := by
  obtain ⟨j,rfl⟩ := z.L.layer.child_index a hi
  have hs : (z.L.layer.children a).points.Pairwise (· < ·) :=
    (List.pairwise_lt_finRange z.n).filter _
  let k : (z.L.layer.children a).Index := ⟨0,z.L.layer.positive a⟩
  have hk : k ≤ j := Nat.zero_le _
  rcases hk.eq_or_lt with rfl | lt
  · exact le_rfl
  · exact (List.pairwise_iff_get.mp hs k j lt).le

theorem Known.child {α : Type} {Γ : Formula.Context α} {z : α → System} (h : Known Γ z)
    (j : ∀ a, Fin (z a).L.count) (hj : Num Γ (fun a => (j a).val)) :
    Num Γ (fun a => ((z a).L.child (j a)).val) := by
  let n := fun a => (z a).n
  have hp := (h.liftFin n).parent Sigma.snd (Num.finIndex Γ n)
  refine firstFin h.positions (p := fun a i => (z a).L.layer.parent i = j a) ?_
    (fun a => (z a).L.child (j a)) (fun a => (z a).L.child_parent (j a))
    (fun a i hlt hi => Nat.not_le_of_gt hlt ((z a).child_min _ _ hi))
  apply (hp.iteEq (hj.liftFin n) (Num.const _ 1) (Num.const _ 0)).congr
  intro b
  split
  · exact (bit_true (Fin.ext ‹_›)).symm
  · exact (bit_false (Fin.ne_of_val_ne ‹_›)).symm

end GI.Quartic.OrdinaryRAM.Regular.Rows.Orbits
