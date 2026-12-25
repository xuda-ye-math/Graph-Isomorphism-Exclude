module

public import GIReduce.Bound.Enumeration.Ordinary.Prepay
public import Isomorphism.First.Enumeration.Large.Entry
public import Isomorphism.Enumeration.Graph

@[expose] public section

/-!
# From a prepaid residual implementation to a graph program

The physical controller only needs a replay for two kinds of entries.
Its register reserve is fixed before the graph inputs are chosen. A
single charge at the root pays for constructing the work prefix.
-/

noncomputable section

namespace GI.Enumeration.Paid

open GI.Bound GI.Faithful.Ordinary
open GI.Faithful.Ordinary.Frame.Enumeration.Model (plan)
open GI.Enumeration.Exact.Funding (Actions Capped fixed prepaid prefund
  paid_correct paid_priced)
open GI.Quartic.Large (Solvers Entry)

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]
variable (base : Frame.Raised.Plan) (k : ℕ) (find w b : Monomial) (r : Tables.Rates)
    (main : GI.CFSG.Factors) (c : ℕ → Monomial) (A : Actions base k find w r c)
    (capped : Capped b c)

abbrev operation :=
  (plan (fixed base k find w b r) k).rates.operation

abbrev rules :=
  (prepaid (plan (fixed base k find w b r) k).rules.aggregate).withLinear
    (operation base k find w b r)

def hard : GI.Quartic.Large.Linear.Family
    (prepaid (plan (fixed base k find w b r) k).rules.aggregate) :=
  fun d hd => prefund (Exact.Funding.hard base k find w b r main (c d) hd (A d hd))

def solvers : Solvers (rules base k find w b r) :=
  fun d hd => (hard base k find w b r main c A d hd).lower (operation base k find w b r)

theorem correct (d : ℕ) (hd : 5 ≤ d) :
    (solvers base k find w b r main c A d hd).Correct :=
  paid_correct _ _ (Exact.Funding.hard_correct base k find w b r main (c d) hd (A d hd))

include capped in
theorem priced (d : ℕ) (hd : 5 ≤ d) :
    Exact.Priced (solvers base k find w b r main c A d hd) :=
  paid_priced _ _ (Exact.Funding.hard_priced base k find w b r main (c d) hd (A d hd) (capped d hd))

def intersections (Q : Entry.Replay Table.reserve (solvers base k find w b r main c A)) :
    Table.Intersections Table.reserve :=
  Large.intersectionsOfEntry main (solvers base k find w b r main c A) Q 0
    (correct base k find w b r main c A) (priced base k find w b r main c A capped) 0

end GI.Enumeration.Paid
