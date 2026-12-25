module

public import GIReduce.Bound.LogSquared.Central.Survey

@[expose] public section

/-!
# Pricing the joint descent

All chief scans use the original permutation domain even after a
restriction. Only successful packings can initiate such a scan.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Central
open GI.FiniteAlgebra GI.Vector.Affine GI.Vector.Affine.Frame
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}

namespace Survey
open GI.LogSquaredBudget (sum product constant)
variable {s : ℕ}

theorem limit (h : N.Envelope k s) :
    ChiefRoute.scanLimit (Fintype.card P) ≤ LogSquaredBudget 0 79 s d := by
  have hp := pointSquare h
  have ht := sum hp (constant 1 s d)
  have hz := sum (sum (sum hp ht) (product hp ht)) (product hp hp)
  norm_num only [Nat.reduceAdd] at hz
  exact hz

def setupA (k : ℕ) := scanA k + (1*k+0)
def setupB (k : ℕ) := scanB k + (2*k+79)+1

variable [DecidableEq P] (t : Ledger N r N.dimension)

def setup := reserve t.tally + t.fee

theorem setup_cost (h : N.Envelope k s) :
    setup t ≤ LogSquaredBudget (setupA k) (setupB k) s d :=
  sum (reserve_bound h t.tally) (t.bound.trans (product (dimension h) (limit h)))

end Survey
end GI.LogSquared.Central
