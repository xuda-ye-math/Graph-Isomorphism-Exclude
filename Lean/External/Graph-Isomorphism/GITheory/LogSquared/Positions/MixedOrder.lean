module

public import GITheory.LogSquared.Positions.MixedRestrict

@[expose] public section

/-!
# Bounding the entire radical-free image after the kernel on fixed positions is solvable
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Named
open Movement Module
variable {G I D : Type} [Group G] [Fintype I] [Fintype D] (A : Named G I)
    (L : Named G D) {s r : ℕ}

open Upper RadicalFree
variable [∀ i, Finite (A.E i)] [∀ i, Finite (L.E i)] [Finite G]
    (main : CFSG) (hr : 1 < r) (hs : 0 < s) (hw : ∀ i, A.width i ≤ r)
    (hl : ∀ i, finrank (L.E i) (L.V i) ≤ 2^s) (ho : L.Observed s)
    (hg : A.SplitGap L r s)

include main hr hs hw hl ho hg

variable [Group.IsSolvable A.kernel] {Q : Type} [Group Q] [Finite Q]
    {q : G →* Q} [Group.IsSolvable q.ker] (hq : Surjective q) (hf : RadicalFree Q)

include hq hf in
theorem split_order :
    Nat.card Q ≤ 2^(fixedRate*(A.dimensions + L.dimensions)) := by
  let _ := Fintype.ofFinite (minima Q)
  obtain ⟨P⟩ := hf.powers
  obtain ⟨D⟩ := exists_lift q hq (system P).product (faithful P)
  have := kernel_solvable D
  have : ∀ i, Finite ((A.onGroup D.L.subtype).E i) := fun i => inferInstanceAs (Finite (A.E i))
  have : ∀ i, Finite ((L.onGroup D.L.subtype).E i) := fun i => inferInstanceAs (Finite (L.E i))
  have ha := A.gap_one q
  have ht (i : Index P) : weight P i ≤ r^2 := by
    have hu : Nat.card (simpleType P i) ≤ Nat.card i.1.val :=
      Nat.card_le_card_of_injective (fun g => (⟨component P i g,component_mem P i g⟩ : i.1.val))
        (fun _ _ he => component_injective P i (congrArg Subtype.val he))
    exact Nat.clog_le_of_le_pow (hu.trans (orbit A hq hf (by decide) ha hw i.1))
  have hp := split_price (A.onGroup D.L.subtype) (L.onGroup D.L.subtype) main D.onto
    (SplitGap.subgroup A L hg D.L) (Observed.subgroup L ho D.L) ht
  refine (order P hf main (fun M => degree A hq hf (by decide) ha hw M (P M))).trans ?_
  exact Nat.pow_le_pow_right (by decide) (combine hr hs hp.1 hp.2 (A.linear_width hw)
    (L.linear_dim hl) (A.square_width hw))

theorem split_beta (u : CompositionChain G) :
    u.beta ≤ 2^(fixedRate*(A.dimensions + L.dimensions)) := by
  obtain ⟨c⟩ := ChiefSeries.exists_for (⊤ : Subgroup G)
  let p := QuotientGroup.mk' c.intersection
  have hp := QuotientGroup.mk'_surjective c.intersection
  have : Group.IsSolvable p.ker := by
    unfold p
    rw [QuotientGroup.ker_mk']
    infer_instance
  obtain ⟨v⟩ := CompositionChain.exists_for (G ⧸ c.intersection)
  rw [Supplement.beta p hp u v]
  exact (Nat.le_of_dvd Nat.card_pos v.beta_dvd).trans
    (A.split_order L main hr hs hw hl ho hg hp (GI.Abelian.Heavy.radical_free c))

end Named

end GI.LogSquared.Positions
end

