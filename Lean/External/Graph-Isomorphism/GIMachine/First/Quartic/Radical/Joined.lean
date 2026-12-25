module

public import GIMachine.First.Quartic.Radical.Collect

@[expose] public section

/-!
# The joined marking on a supplied group element

The point count, cluster count and both tables include the final singleton.
The active mask is full for the numbered action.
-/

namespace GI.RAM.First.Quartic.Collect

open Formula GI.Tables.Label GI.Tables.Label.Marking.Join GI.RAM.First.Affine.Single

section Algebra

variable {G : Type} [Group G]

theorem parent_rule :
    Affine.Single.Field (Marking.m (H := G)) (fun M j => (M.layer.parent j).val) where
  left M N j := by change (parent M N _).val = _; rw [parent_left]; rfl
  right M N j := by change (parent M N _).val = _; rw [parent_right]; rfl
  last i := Fin.eq_zero i ▸ rfl

theorem point_rule (g : G) :
    Affine.Single.Field (Marking.n (H := G)) (fun M j => (M.points.toPerm g j).val) where
  left M N j := by
    change ((action M.points N.points).act _ g⁻¹).val = _
    rw [act_left]
    rfl
  right M N j := by
    change ((action M.points N.points).act _ g⁻¹).val = _
    rw [act_right]
    rfl
  last i := by
    exact Fin.eq_zero ((Marking.singleton G).points.toPerm g i) |>.symm ▸ rfl

end Algebra

variable {α : Type} {Γ : Context α} {G : α → Type} [∀ i, Group (G i)]
    (l : ∀ i, List (Marking (G i))) (g : ∀ i, G i)

theorem joined (hl : Num Γ (fun i => (l i).length))
    (h : Marked (Γ.bindFin fun i => (l i).length) (fun j => (l j.1).get j.2)
      (fun j => g j.1))
    (active : ∀ i, (combine (l i)).active = Finset.univ) :
    Marked Γ (fun i => combine (l i)) g := by
  have hn := total_num (fun _ => Marking.n) l hl h.n
  have hm := total_num (fun _ => Marking.m) l hl h.m
  refine ⟨(hn.add (Num.const _ 1)).congr (fun i => (points (l i)).symm),
    (hm.add (Num.const _ 1)).congr (fun i => (parents (l i)).symm),?_,?_,?_⟩
  · exact entries (fun _ M j => (M.layer.parent j).val) l (fun _ => Marking.m)
      hl h.n h.m h.parent (fun _ => parent_rule)
  · apply (Num.const _ 1).congr
    intro j
    exact (Image.bit_true (by rw [active]; exact Finset.mem_univ _)).symm
  · exact entries (fun i M j => (M.points.toPerm (g i) j).val) l (fun _ => Marking.n)
      hl h.n h.n h.move (fun i => point_rule (g i))

end GI.RAM.First.Quartic.Collect
