module

public import GITheory.Group.Height.Outer.Geck.Small.Ambient
public import GITheory.Group.Height.Outer.Geck.Bruhat.SplitHeight
public import GITheory.Group.Height.Outer.Geck.Collect.Parabolic

@[expose] public section

/-!
# Finite images of the split Geck group over small fields

The Weyl kernel divides the order of a product of field unit groups.
Together with the positive chart and the Bruhat relations this gives
the height estimate for every finite quotient.
-/

namespace GI.Geck.Bruhat

open RootPairing GI.Height.OuterBudget

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] [P.IsReduced]

theorem split_torus_order (s : Coloring b) (K : Type*) [Field K] [Finite K] :
    Nat.card (splitDatum b K).H ≤ Nat.card K ^ Nat.card ι := by
  have hp : 0 < Nat.card K - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  exact (Nat.le_of_dvd (pow_pos hp _) (diagonal_card_dvd s K)).trans
    (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

variable {K : Type*} [Field K] [Finite K] {T : Type} [Group T] [Finite T]

theorem split_low_small (s : Coloring b) (h : (splitDatum b K).Laws)
    (hi : Nat.card ι ≤ 240) (hr : b.support.card ≤ 8)
    (hu : Nat.card (splitDatum b K).U ≤ Nat.card K ^ 240) (hq : Nat.card K ≤ 256)
    (p : group b K →* T) (hp : Function.Surjective p) : Low T := by
  let _ := split_group_finite b K
  have ht := (split_torus_order s K).trans (Nat.pow_le_pow_right Nat.card_pos hi)
  have hs : Nat.card (splitDatum b K).simple ≤ 8 := by
    change Nat.card (b.support : Set ι) ≤ 8
    rwa [Nat.card_coe_set_eq,Set.ncard_coe_finset]
  exact (splitDatum b K).low_small_quotient h (group b K) (split_N_le b K)
    (split_X_le b K) (splitWeights s K) (fun _ => le_rfl) hu ht hi hs hq
    (split_generated b K) p hp

theorem split_small (s : Coloring b) (hi : Nat.card ι ≤ 240) (hr : b.support.card ≤ 8)
    (hq : Nat.card K ≤ 256) (p : group b K →* T) (hp : Function.Surjective p) : Low T :=
  split_low_small s (split_bruhat b K) hi hr (upper_card hi) hq p hp

end GI.Geck.Bruhat
