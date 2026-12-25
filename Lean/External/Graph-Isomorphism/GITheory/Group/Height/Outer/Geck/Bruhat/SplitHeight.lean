module

public import GITheory.Group.Height.Outer.Geck.Bruhat.Split
public import GITheory.Group.Height.Outer.Geck.Bruhat.SplitSupport
public import GITheory.Group.Height.Outer.Geck.Small.Transfer

@[expose] public section

/-!
# Split outer height from positive coordinates

The diagonal group has order prime to the defining characteristic.
The opposite chart is transported along a representative of a longest
element. The only matrix inputs left here are the positive chart and
the commutator support relation.
-/

namespace GI.Geck.Bruhat

open RootPairing GI.Height.OuterBudget

section Field

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] [P.IsReduced]

theorem split_group_finite (b : P.Base) (K : Type*) [Field K] [Finite K] :
    Finite (group b K) :=
  Finite.of_injective (fun g : group b K => g.val.toFun)
    (fun _ _ he => Subtype.ext (LinearEquiv.ext (congrFun he)))

theorem split_torus_prime (s : Coloring b) (K : Type*) [Field K] [Finite K] :
    ¬ ringChar K ∣ Nat.card (diagonal b K) := by
  let _ := Fintype.ofFinite K
  have hp := CharP.char_is_prime K (ringChar K)
  have hf : ringChar K ∣ Nat.card K := by
    rw [Nat.card_eq_fintype_card]
    exact (CharP.cast_eq_zero_iff K _ _).mp (Nat.cast_card_eq_zero K)
  intro hd
  have he := hp.dvd_of_dvd_pow (hd.trans (diagonal_card_dvd s K))
  have h := Nat.dvd_sub hf he
  rw [show Nat.card K - (Nat.card K - 1) = 1 by have := Nat.card_pos (α := K); omega] at h
  exact hp.not_dvd_one h

end Field

theorem split_low_of_coordinates {ι : Type} {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} [Fintype ι] [P.IsReduced] {b : P.Base}
    (s : Coloring b) (K : Type) [Field K] [Finite K]
    (support : ∀ (i : b.support) (j : ι), b.IsPos j → j ≠ i.val →
      ⁅(frame b K i).root,(frame b K j).root⁆ ≤ (splitDatum b K).rest i)
    (c : ((splitWeights s K).reindex (fun i : {i // b.IsPos i} => i.val)).Coordinates
      (splitDatum b K).U)
    (hi : Nat.card ι ≤ 240) (hq : 5 < Nat.card K) :
    @Low (group b K) _ (split_group_finite b K) := by
  let _ := split_group_finite b K
  let _ : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  let _ : IsMulCommutative (splitDatum b K).H := diagonal_abelian s K
  obtain ⟨hs,hp,hn⟩ := split_sides s K hq
  exact (splitDatum b K).low_subgroup (split_laws b K support) (group b K)
    (split_N_le b K) (split_X_le b K) (split_isPGroup b K (p := ringChar K))
    (split_torus_prime s K) (split_disjoint b K) (split_longest b K)
    (splitWeights s K) hs (fun _ => show 4 ≤ Nat.card K by omega) hp hn c (splitOppositeCoordinates s K c)
    hi (split_generated b K)

end GI.Geck.Bruhat
