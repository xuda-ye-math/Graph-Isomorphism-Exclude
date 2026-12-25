module

public import GIReduce.Bound.Ordinary.Matching.Residual

@[expose] public section

/-!
# Closing the projected matching reduction

The table service is a reduction to short requests. It supplies
no solution oracle and uses the same degree parameter throughout.
-/

namespace GI.Faithful.Ordinary.Matching.Residual

open GI.Tables

variable {d a b : ℕ} {hd : 5 ≤ d} {c : Rules} {r : Rates}
    {ord : Simple.ExceptionalOrder.{0} d a} (A : Matching.Residual c d hd ord)
    (e : ℕ) (V : Inflated.AffineSolver d c.index) (hp : V.Priced b)
    (T : Tables.Reduction r d) (ht : T.Correct) (hc : T.Priced)

def upgrade (ord : Simple.ExceptionalOrder.{0} d a) :
    Upgrade c (c.withMatching r a b e) r a b e d where
  use j := c.kit r a b e j ord V hp T ht hc
  bits j := c.matching_length r a b e j
  degree j := c.matching_degree r a b e j
  calls j := c.matching_calls r a b e j
  work j := c.matching_work r a b e j

def lower : Ordinary.Residual (c.withMatching r a b e) d hd :=
  A.compile (upgrade e V hp T ht hc ord)

theorem lower_correct (ha : A.Correct) : (A.lower e V hp T ht hc).Correct :=
  A.compile_correct (upgrade e V hp T ht hc ord) ha

theorem lower_priced (ha : A.Priced) : (A.lower e V hp T ht hc).Priced :=
  A.compile_priced (upgrade e V hp T ht hc ord) ha

end GI.Faithful.Ordinary.Matching.Residual
