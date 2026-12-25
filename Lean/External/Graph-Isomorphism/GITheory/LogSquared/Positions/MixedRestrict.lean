module

public import GITheory.LogSquared.Positions.MixedBudget
public import GITheory.LogSquared.Positions.MoveKernels

@[expose] public section

/-!
# The two estimates persist on actual subgroups
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Named
open Movement Module
variable {G I D : Type} [Group G] [Fintype I] [Fintype D] (A : Named G I)
    (L : Named G D) {s r : ℕ}

omit [Fintype I] in
theorem Observed.subgroup (h : A.Observed s) (F : Subgroup G) :
    (A.onGroup F.subtype).Observed s := by
  intro i
  obtain ⟨X,hX,u,hx,hu⟩ := h i
  exact ⟨X,hX,u.comp F.subtype,hx,fun x hx' => hu (show x.val ∈ u.ker from hx')⟩

theorem SplitGap.subgroup (h : A.SplitGap L r s) (F : Subgroup G) :
    (A.onGroup F.subtype).SplitGap (L.onGroup F.subtype) r s := by
  intro H hH hn
  have he : H.map F.subtype ≠ ⊥ := fun he =>
    hn (Subgroup.map_injective F.subtype_injective (he.trans (Subgroup.map_bot _).symm))
  have hw := h _ (Group.IsPerfect.map F.subtype) he
  simp only [movement,along] at hw
  exact hw

theorem linear_dim (h : ∀ i, finrank (A.E i) (A.V i) ≤ 2^s) :
    A.linearCost ≤ s*A.dimensions := by
  rw [dimensions,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.clog_le_of_le_pow (h i))

theorem gap_one [Group.IsSolvable A.kernel] {Q : Type} [Group Q] (q : G →* Q) :
    A.Gap q 1 := by
  intro H hH hn
  by_contra! he
  have hw := Finset.sum_eq_zero_iff.mp (show A.movement H = 0 by omega)
  have hl : H ≤ A.kernel := by
    refine le_iInf fun i => le_iInf fun hi => ?_
    intro x hx
    exact (Test.ker_iff _ _).mpr ((trivial_iff _ _).mp (hw i hi) x hx)
  have : Nontrivial H := H.nontrivial_iff_ne_bot.mpr (fun hb => hn (hb.le.trans bot_le))
  exact Group.IsPerfect.not_isSolvable H
    (Group.isSolvable_of_isSolvable_injective (inclusion_injective hl))

end Named

end GI.LogSquared.Positions
end

