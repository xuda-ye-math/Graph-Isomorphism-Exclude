module

public import GIReduce.Table.Quartic.Service

@[expose] public section

/-!
# Space paid by the actual setup charge

The request scale and the original packet size are both covered by
the domain term of the radical search. This pays for the unary header
even when the radical is trivial or no query is issued.
-/

namespace GI.Tables.Fixed.Quartic

open GI.Quartic GI.Simple GI.Faithful GI.Tables.Fixed.Radical

variable {G : Type} [Group G] {d k s : ℕ} (r : Rates)

theorem domain_bound (x : ImageTask d k) :
    requestScale d ≤ (Radical.Cost.domain (exponent d)).eval (Scales.mk d).P x.N := by
  have hn := x.min_size
  exact (request_le_cutoff d).trans
    ((Nat.pow_le_pow_right (Scales.mk d).P_pos
      (show exponent d ≤ sparseExponent (exponent d) 0 by unfold sparseExponent; omega)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (show 0 < x.N by omega))))

theorem decompose_reserve (x : ImageTask d k) :
    (Radical.Cost.domain (exponent d)).eval (Scales.mk d).P x.N ≤ (decompose r x).2 := by
  have hn : 0 < x.N := lt_of_lt_of_le (by decide) x.min_size
  dsimp only [decompose,Radical.Cost.reserve,Radical.Cost.units]
  exact (((Nat.le_self_pow (by decide : (12 : ℕ) ≠ 0) _).trans (Nat.le_add_left _ _)).trans
    (Nat.le_mul_of_pos_right _ (Nat.add_pos_left (Nat.pow_pos hn) _))).trans
      ((Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _))).trans (Nat.le_add_left _ _))

theorem prepare_reserve (x : ImageTask d 10) :
    (Radical.Cost.domain (exponent d)).eval (Scales.mk d).P x.N ≤ (prepare r x).price := by
  have h := decompose_reserve (splitRates r) x
  dsimp only [prepare]
  split
  · exact h
  exact h.trans (Nat.le_add_left _ _)

variable {R : Numbered d s G} {t : Tables.Input G} (hd : 5 ≤ d) (x : Residual R t 10)
    (f : Replies R (finalRates r d) t)

theorem request_le_prepare (x : ImageTask d 10) : requestScale d ≤ (prepare r x).price :=
  (domain_bound x).trans (prepare_reserve r x)

theorem prepare_le_expand :
    (prepare r (task x).image).price ≤ (expand r hd x).localCost f := by
  dsimp only [expand,Query.localCost,setup]
  exact ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)

theorem request_le_expand : requestScale d ≤ (expand r hd x).localCost f :=
  (request_le_prepare r _).trans (prepare_le_expand r hd x f)

theorem packet_le_expand : t.measure R ≤ (expand r hd x).localCost f :=
  (Radical.Cost.inside (task x).image).trans
    ((prepare_reserve r _).trans (prepare_le_expand r hd x f))

end GI.Tables.Fixed.Quartic
