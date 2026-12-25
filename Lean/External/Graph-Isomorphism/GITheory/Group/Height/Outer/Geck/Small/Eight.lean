module

public import GITheory.Group.Height.Outer.Geck.Small.Rank
public import GITheory.Group.Geck.Frobenius

@[expose] public section

/-!
# Small diagram images through base field size nine

The rank bound on the Weyl group leaves enough room for the full
cubic or quadratic extension at base field sizes through nine. Every
subgroup of the diagram fixed points and every image of such a
subgroup inherit the small-order bound.
-/

namespace GI.Geck.Bruhat

open RootPairing GI.Height.OuterBudget

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] [P.IsReduced]
    {e p m : ℕ} [Fact p.Prime]

set_option exponentiation.threshold 1024 in
theorem diagram_split_nine (h : TwistedType b e) (hm : 0 < m) (hq : p^m ≤ 9) :
    Nat.card (group b (GaloisField p (m*e))) ≤ 2^1024 := by
  obtain ⟨s⟩ := twisted_coloring h
  rcases h with ⟨h,rfl⟩ | ⟨h,rfl⟩
  · have hk : Nat.card (GaloisField p (m*3)) ≤ 9^3 := by
      rw [GaloisField.card p _ (Nat.mul_pos hm (by decide)).ne',pow_mul]
      exact Nat.pow_le_pow_left hq _
    exact (split_order_of_rank s hk (h.card Code.d4)).trans (by rw [h.rank]; decide)
  · have hk : Nat.card (GaloisField p (m*2)) ≤ 9^2 := by
      rw [GaloisField.card p _ (Nat.mul_pos hm (by decide)).ne',pow_mul]
      exact Nat.pow_le_pow_left hq _
    exact (split_order_of_rank s hk (h.card Code.e6)).trans (by rw [h.rank]; decide)

variable {T : Type*} [Group T]

theorem diagram_tiny_nine (D : Diagram b) (h : TwistedType b e)
    (hm : 0 < m) (hq : p^m ≤ 9) (U : Subgroup (D.standard p m e))
    (q : U →* T) (onto : Function.Surjective q) : Nat.card T ≤ 2^1024 := by
  let _ := split_group_finite b (GaloisField p (m*e))
  exact (Nat.card_le_card_of_surjective _ onto).trans (U.card_le_card_group.trans
    ((D.standard p m e).card_le_card_group.trans (diagram_split_nine h hm hq)))

theorem diagram_tiny_eight (D : Diagram b) (h : TwistedType b e)
    (hm : 0 < m) (hq : p^m ≤ 8) (U : Subgroup (D.standard p m e))
    (q : U →* T) (onto : Function.Surjective q) : Nat.card T ≤ 2^1024 :=
  diagram_tiny_nine D h hm (hq.trans (by decide)) U q onto

theorem diagram_tiny_eight_low {S : Type} [Group S] [Finite S] (D : Diagram b)
    (h : TwistedType b e) (hm : 0 < m) (hq : p^m ≤ 8) (U : Subgroup (D.standard p m e))
    (q : U →* S) (onto : Function.Surjective q) : Low S :=
  Low.of_small (diagram_tiny_eight D h hm hq U q onto)

end GI.Geck.Bruhat
