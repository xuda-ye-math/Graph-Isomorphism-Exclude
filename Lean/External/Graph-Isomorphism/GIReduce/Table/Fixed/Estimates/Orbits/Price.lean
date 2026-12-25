module

public import GIReduce.Table.Fixed.Estimates.Orbits.Units

@[expose] public section

/-!
# A priced candidate producer under the component estimate

The component estimate enters only in the completeness proof. The
computed list and the operation count are independent of its proof.
-/

namespace GI.Tables.Fixed.Represented.AffineScan

open GI.Bound

variable (r : Rates) {d k c : ℕ} (hk : 14 + 3*c ≤ k + 4)
    (bound : Simple.ComponentBound.{0} d (Scales.mk d).P c)

def extra : Monomial := ⟨0,16 + r.operation⟩

def enumeration : Enumeration d k (max 2 c) :=
  Enumeration.ofCandidates
    (fun x F h => (build x F h).data)
    (fun x F _ => units x F * x.N^r.operation)
    (fun x F h => (build x F h).length)
    (fun x F h => (build x F h).complete c hk bound)

theorem priced : (enumeration r hk bound).Priced (supplement r (extra r)) := by
  intro x F h
  have hn := le_trans (by decide : 2 ≤ 16) x.min_size
  apply le_trans _ (Monomial.plus_eval r.localPrice.work (extra r) (Scales.mk d).P_pos hn)
  apply le_trans _ (Nat.le_add_left _ _)
  rw [extra,Monomial.eval,pow_zero,one_mul,Nat.pow_add]
  exact Nat.mul_le_mul_right _ (units_bound x F)

end GI.Tables.Fixed.Represented.AffineScan
