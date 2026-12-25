module

public import GIReduce.Bound.Ordinary.Exact.Structural
public import GIReduce.Table.Fixed.Prefix.Matching

@[expose] public section

/-!
# Closing the exact solver with the fixed table reduction

The proven table strategy supplies every matching question in the
prefix. Its rates and affine exponent are unchanged.
-/

namespace GI.Faithful.Ordinary.Exact.Structural

open GI.Tables GI.Faithful.Ordinary.Matching

variable {d a b : ℕ} {c : Rules} (r : Rates) (hd : 5 ≤ d)
    (aut : Simple.ExceptionalAut.{0} d a)
    (A : Structural c d hd aut.order) (V : Inflated.AffineSolver d c.index) (hp : V.Priced b)

def lower : Exact.Solver ((rules c r a b).withLinear r.operation) d :=
  (A.compile (Matching.Residual.upgrade r.operation V hp (tables r hd aut)
    (tables_correct r hd aut) (tables_priced r hd aut) aut.order)).lower r.operation

theorem lower_correct (ha : A.Correct) : (lower r hd aut A V hp).Correct :=
  Exact.Residual.lower_correct _ _ (A.compile_correct _ ha)

theorem lower_priced (ha : A.Priced) : (lower r hd aut A V hp).Priced :=
  Exact.Residual.lower_priced _ _ (A.compile_priced _ ha)

end GI.Faithful.Ordinary.Exact.Structural
