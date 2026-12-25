module

public import GIReduce.Bound.Ordinary.Elementary.Join

@[expose] public section

/-!
# Reducing an arbitrary affine equation to large simple equations

The small-module test is repeated after each cut with the same size
parameter. The next module is selected only after the previous answer
has restricted the pair group.
-/

noncomputable section

namespace GI.Vector.Affine.Large

open GI.Faithful.Inflated

variable {p d k s b : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : Frame.{0,0} p P d} (A : AffineSolver d k) (ha : A.Priced b)

def build {N : Frame.{0,0} p P d} (x : Job N) (h : N.Bounds s) (u : M.Source N) :
    Plan M k s b x := by
  if hs : N.bits ≤ (d+2+Nat.clog 2 s)^k then
    exact Plan.small x h M A ha hs
  else
    have hw := lt_of_not_ge hs
    have hn := Plan.positive hw
    match N.select hn with
    | .inr hi => exact Plan.submit x h b u hn hi.down hw
    | .inl C =>
      exact Plan.join x C h (build (x.quotient C) (h.upper C) (u.upper C)) fun a hl hv =>
        build (x.checkedResidual C a hv) (h.lower C a.generators hl) (u.lower C a.generators)
termination_by N.dimension
decreasing_by
  · exact C.upper_lt
  · exact C.lower_lt

def reduce (x : Job M) (h : M.Bounds s) : Plan M k s b x :=
  build A ha x h (Frame.Source.start M)

end GI.Vector.Affine.Large
