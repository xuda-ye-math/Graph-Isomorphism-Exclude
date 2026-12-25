module

public import GIReduce.Bound.Ordinary.Canonical.Matching
public import GIReduce.Table.Fixed.Prefix.ExactLower

@[expose] public section

/-!
# A closed ordinary solver from finite structural registers

The layer and matching prefix uses the fixed table reduction.
Only the branch after all these tests needs the registered algorithm.
-/

namespace GI.Faithful.Ordinary.Exact.Registered

open GI.Tables GI.Faithful.Ordinary.Matching

variable {d a b : ℕ} {c : Rules} (r : Rates) (hd : 5 ≤ d)
    (aut : Simple.ExceptionalAut.{0} d a)
    (A : Registered c d hd aut.order) (V : Inflated.AffineSolver d c.index) (hp : V.Priced b)

def lower : Exact.Solver ((rules c r a b).withLinear r.operation) d :=
  (A.compile (Matching.Residual.upgrade r.operation V hp (tables r hd aut)
    (tables_correct r hd aut) (tables_priced r hd aut) aut.order)).lower r.operation

theorem lower_correct (ha : A.Correct) : (lower r hd aut A V hp).Correct :=
  Exact.Residual.lower_correct _ _ (A.compile_correct _ ha)

theorem lower_priced (ha : A.Priced) : (lower r hd aut A V hp).Priced :=
  Exact.Residual.lower_priced _ _ (A.compile_priced _ ha)

end GI.Faithful.Ordinary.Exact.Registered
