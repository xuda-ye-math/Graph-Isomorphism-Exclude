module

public import GIReduce.Table.Fixed.Estimates.Search.Units

@[expose] public section

/-!
# The normal splitter with an internal section search
-/

namespace GI.Tables.Fixed.AtomSearch

open GI.Bound GI.Service

variable {d k : ℕ} (r : Rates)

def extra : Monomial := ⟨0,32 + r.operation⟩

def search (d k : ℕ) : Search d k where
  choose x B U h := (B.findAtom U h.strict, units x.b * x.N^r.operation)

theorem priced : (search r d k).Priced (supplement r (extra r)) := by
  intro x B U h
  have hn := le_trans (by decide : 2 ≤ 16) x.min_size
  apply le_trans _ (Monomial.plus_eval r.localPrice.work (extra r) (Scales.mk d).P_pos hn)
  apply le_trans _ (Nat.le_add_left _ _)
  rw [extra,Monomial.eval,pow_zero,one_mul,Nat.pow_add]
  exact Nat.mul_le_mul_right _ (units_bound x.min_size x.rows)

end GI.Tables.Fixed.AtomSearch
