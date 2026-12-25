module

public import GITheory.LogSquared.Positions.UpperCost

@[expose] public section

/-!
# A linear log-order bound when every nontrivial perfect subgroup moves
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Upper
open RadicalFree Module GI.Abelian.Heavy
variable {I G Q : Type} [Group G] [Group Q] [Fintype I] (A : Named G I)
    [∀ i, Finite (A.E i)] [Finite G] [Finite Q] {q : G →* Q}
    [Group.IsSolvable q.ker] (hq : Surjective q) (hr : RadicalFree Q)
    {k : ℕ} (hk : 0 < k) (hg : A.Gap q k)

include hq hr hk hg

theorem quotient (main : CFSG) (hw : ∀ i, A.width i ≤ k) :
    Nat.card Q ≤ 2^(fixedRate*A.dimensions) := by
  let _ := Fintype.ofFinite (minima Q)
  obtain ⟨P⟩ := hr.powers
  have hp := bound P A hq hg main
  exact (order P hr main (fun M => degree A hq hr hk hg hw M (P M))).trans
    (Nat.pow_le_pow_right (by decide) (collect hk hp.1 hp.2 (A.linear_width hw) (A.square_width hw)))

end Upper

namespace Named
open Upper
variable {I G : Type} [Group G] [Fintype I] (A : Named G I)
    [∀ i, Finite (A.E i)] [Finite G] {r : ℕ} (hr : 0 < r)
    (hw : ∀ i, A.width i ≤ r) (main : CFSG)

include main hr hw

theorem fixed (h : ∀ H : Subgroup G, Group.IsPerfect H → H ≠ ⊥ → r ≤ A.movement H)
    (u : CompositionChain G) : u.beta ≤ 2^(fixedRate*A.dimensions) := by
  obtain ⟨c⟩ := ChiefSeries.exists_for (⊤ : Subgroup G)
  let p := QuotientGroup.mk' c.intersection
  have hp := QuotientGroup.mk'_surjective c.intersection
  have : Group.IsSolvable p.ker := by
    unfold p
    rw [QuotientGroup.ker_mk']
    infer_instance
  have hg : A.Gap p r := fun H hH hn => h H hH (fun he => hn (he.le.trans bot_le))
  obtain ⟨v⟩ := CompositionChain.exists_for (G ⧸ c.intersection)
  rw [Supplement.beta p hp u v]
  exact (Nat.le_of_dvd Nat.card_pos v.beta_dvd).trans
    (Upper.quotient A hp (GI.Abelian.Heavy.radical_free c) hr hg main hw)

end Named

end GI.LogSquared.Positions
end

