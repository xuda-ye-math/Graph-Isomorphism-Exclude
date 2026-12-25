module

public import GITheory.Group.Height.Price
public import GITheory.Group.Height.Layer

@[expose] public section

/-!
# Largest price of a nonabelian composition factor

Use the max monoid in the composition-factor tally. Exact sequences
therefore compute the larger of the two prices even when the two
series are chosen independently.
-/

noncomputable section

namespace GI.Height

universe u

structure Peak where
  val : ℕ

instance : Zero Peak := ⟨⟨0⟩⟩
instance : Add Peak := ⟨fun a b => ⟨max a.val b.val⟩⟩

instance : AddCommMonoid Peak where
  nsmul := nsmulRec
  zero_add a := congrArg Peak.mk (max_eq_right (Nat.zero_le a.val))
  add_zero a := congrArg Peak.mk (max_eq_left (Nat.zero_le a.val))
  add_assoc a b c := congrArg Peak.mk (max_assoc _ _ _)
  add_comm a b := congrArg Peak.mk (max_comm _ _)

open scoped Classical in
def peakWeight : Weight.{u} Peak where
  get T := if IsMulCommutative T then 0 else ⟨price T⟩
  congr := by
    intro T S _ _ e
    have he : IsMulCommutative T ↔ IsMulCommutative S := by
      rw [isMulCommutative_iff,isMulCommutative_iff]
      exact ⟨fun h a b => e.symm.injective (by rw [map_mul,map_mul,h]),
        fun h a b => e.injective (by rw [map_mul,map_mul,h])⟩
    simp only [he,price_congr e]

def peak (G : Type u) [Group G] [Finite G] := (peakWeight.total G).val

def coarse (G : Type u) [Group G] [Finite G] := peak G + slack (volume G)

namespace peak

variable {G H : Type u} [Group G] [Group H] [Finite G] [Finite H]

theorem congr (e : G ≃* H) : peak G = peak H :=
  congrArg Peak.val (peakWeight.total_congr e)

theorem zero (G : Type u) [Group G] [Finite G] [Subsingleton G] : peak G = 0 :=
  congrArg Peak.val (peakWeight.total_zero G)

theorem simple (G : Type u) [Group G] [Finite G] [IsSimpleGroup G] [Group.IsPerfect G] :
    peak G = price G := by
  have h : ¬ IsMulCommutative G := fun h =>
    top_ne_bot (Group.IsPerfect.commutator_eq_top.symm.trans ((commutator_eq_bot_iff G).mpr h))
  rw [peak,peakWeight.total_simple]
  simp [peakWeight,h]

theorem quotient (K : Subgroup G) [K.Normal] :
    peak G = max (peak K) (peak (G ⧸ K)) :=
  congrArg Peak.val (peakWeight.quotient K)

theorem surjection (p : G →* H) (hp : Function.Surjective p) :
    peak G = max (peak p.ker) (peak H) :=
  congrArg Peak.val (peakWeight.surjection p hp)

theorem image (p : G →* H) (hp : Function.Surjective p) : peak H ≤ peak G :=
  (le_max_right _ _).trans (surjection p hp).ge

theorem prod : peak (G × H) = max (peak G) (peak H) :=
  congrArg Peak.val peakWeight.prod

theorem solvable (G : Type u) [Group G] [Finite G] [Group.IsSolvable G] : peak G = 0 := by
  rcases subsingleton_or_nontrivial G with h|h
  · exact zero G
  obtain ⟨N,_,_⟩ := exists_simple_quotient G
  have hn : N ≠ ⊤ := QuotientGroup.nontrivial_iff.mp inferInstance
  have hs : Nat.card N < Nat.card G := by
    simpa using Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hn)
  have hc : IsMulCommutative (G ⧸ N) := by
    by_contra he
    have := Simple.perfect_of_nonabelian he
    exact Group.IsPerfect.not_isSolvable (G ⧸ N) inferInstance
  rw [quotient N,solvable N,peak,peakWeight.total_simple]
  simp [peakWeight,hc]
  rfl
termination_by Nat.card G
decreasing_by exact hs

theorem bound (G : Type u) [Group G] [Finite G] :
    peak G ≤ multiplier * cap (volume G) := by
  rcases subsingleton_or_nontrivial G with h|h
  · rw [zero G]; exact Nat.zero_le _
  obtain ⟨N,_,_⟩ := exists_simple_quotient G
  have hn : N ≠ ⊤ := QuotientGroup.nontrivial_iff.mp inferInstance
  have hs : Nat.card N < Nat.card G := by
    simpa using Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hn)
  rw [quotient N,volume.quotient N]
  apply max_le
  · exact (bound N).trans (Nat.mul_le_mul_left _ (cap.mono (Nat.le_add_right _ _)))
  by_cases h : IsMulCommutative (G ⧸ N)
  · rw [solvable _]; exact Nat.zero_le _
  have := Simple.perfect_of_nonabelian h
  rw [simple (G ⧸ N)]
  exact (price_le_cap (G ⧸ N)).trans
    (Nat.mul_le_mul_left _ (cap.mono (Nat.le_add_left _ _)))
termination_by Nat.card G
decreasing_by exact hs

end peak
end GI.Height


