module

public import GIReduce.Table.Fixed.Prefix.Service
public import GIReduce.Table.Primitive.Reduction
public import GIReduce.Bound.Ordinary.Matching.Specialize

@[expose] public section

/-!
# Instantiating projected matching with the verified table reduction

The primitive service supplies the complete adaptive table algorithm.
No new assumption is made about subgroups, coordinate multiplicity,
or the order of an alternating group.
-/

namespace GI.Faithful.Ordinary.Matching

open GI.Tables

def rates (r : Rates) (a : ℕ) := PrimitiveCost.rates (Fixed.Prefix.finalRates r a) 10

def rules (c : Rules) (r : Rates) (a b : ℕ) :=
  c.withMatching (rates r a) a b r.operation

theorem same_index (c : Rules) (r : Rates) (a b : ℕ) :
    c.index = (rules c r a b).index := by
  rw [rules,Rules.withMatching,Rules.enlarged]

variable {d a b : ℕ} {c : Rules} (r : Rates) (hd : 5 ≤ d)
    (aut : Simple.ExceptionalAut.{0} d a)

def tables : Tables.Reduction (rates r a) d :=
  (Fixed.Prefix.service r hd aut).reduction ((by decide : 1 ≤ 5).trans hd)

theorem tables_correct : (tables r hd aut).Correct :=
  (Fixed.Prefix.service r hd aut).reduction_correct _ (Fixed.Prefix.service_correct r hd aut)

theorem tables_priced : (tables r hd aut).Priced :=
  (Fixed.Prefix.service r hd aut).reduction_priced _ (Fixed.Prefix.service_priced r hd aut)

variable (A : Residual c d hd aut.order) (V : Inflated.AffineSolver d c.index) (hp : V.Priced b)

def reduce : Ordinary.Residual (rules c r a b) d hd :=
  A.lower r.operation V hp (tables r hd aut) (tables_correct r hd aut) (tables_priced r hd aut)

theorem reduce_correct (ha : A.Correct) : (reduce r hd aut A V hp).Correct :=
  A.lower_correct r.operation V hp _ _ _ ha

theorem reduce_priced (ha : A.Priced) : (reduce r hd aut A V hp).Priced :=
  A.lower_priced r.operation V hp _ _ _ ha

end GI.Faithful.Ordinary.Matching
