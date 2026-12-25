module

public import GIReduce.Bound.Height.AlignedTables.Quartic.Classes.Representatives

@[expose] public section

/-!
# The kernel read by the selected panel

For an element with trivial top, the computed labels detect precisely
the main maps on selected rows. On unselected rows the removed group
is trivial and the comparison imposes no condition.
-/

namespace GI.Faithful.Linked.Presented.Classes

open GI.Height GI.Height.Alignment

variable {G Q : Type} [Group G] [Group Q] [Finite G] [DecidableEq G]
    {d m s k n : ℕ} {x : Presented d m s k n G Q} {Φ : ℝ}
    {S : Schedule x.P Φ} (D : Classes S)

theorem action_one (y : x.P.read.ker) :
    D.cuts.action y.val = 1 ↔ ∀ i, S.links.Selected i →
      mainMap (S.links.W i) (Copies.rows x.P y i) = 1 := by
  rw [D.cuts.top_iff D.detected]
  constructor
  · intro h i hi
    have ht := h i
    rw [D.removed i hi] at ht
    exact (QuotientGroup.eq_one_iff _).mpr ht
  intro h i
  by_cases hi : S.links.Selected i
  · rw [D.removed i hi]
    exact (QuotientGroup.eq_one_iff _).mp (h i hi)
  have hr : D.cuts.removed i = ⊥ :=
    ite_eq_right (mt (D.flags i).mp hi)
  rw [hr]
  apply Subgroup.mem_centralizer_iff.mpr
  intro z hz
  rw [Subgroup.mem_bot.mp hz,one_mul,mul_one]

theorem kernel_compatible (y : x.P.read.ker) (h : D.cuts.action y.val = 1) :
    y ∈ S.compatible := by
  have hy := (D.action_one y).mp h
  intro i hi j he
  exact ⟨1,(map_one _).trans (hy i hi).symm,
    (map_one _).trans (hy j (hi.transfer he)).symm⟩

theorem action_lift (y : x.P.read.ker) (hy : y ∈ S.compatible) :
    ∃ w : D.joined.P.read.ker, D.panel.action w.val = D.cuts.action y.val := by
  obtain ⟨w,hw⟩ := D.matching_rows y hy
  refine ⟨w,?_⟩
  change D.cuts.action (D.includeKernel w).val = D.cuts.action y.val
  rw [← mul_inv_eq_one,← map_inv,← map_mul]
  apply (D.action_one (D.includeKernel w * y⁻¹)).mpr
  intro i hi
  rw [map_mul,map_inv,Pi.mul_apply,Pi.inv_apply,map_mul,map_inv,hw i hi,mul_inv_cancel]

end GI.Faithful.Linked.Presented.Classes
