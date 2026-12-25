module

public import Isomorphism.SingleExponential.Projection.Cap
public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Packet

@[expose] public section

/-!
# Reverse walk data

The plan records the original chain with cutoff zero. Each local
packet retains a copy of the input with its single-exponential
reserve. Pairs always act on the unmodified source domain.
-/

namespace GI.RAM.QuarticProjection.SingleExponential.Inflation

open GI.Faithful GI.Faithful.Layer
export GI.RAM.QuarticProjection.Inflation (slice tag row plan ShortAt)

variable {d : ℕ}

def payload (N : ℕ) (t : TopQuestion d) (B U : Slice t.J) (z : t.AtSlice U) :=
  Driver.frame (capped N t) ++ (Driver.frame (slice B) ++
    (Driver.frame (slice U) ++ Cyclic.pairs t z.data))

def initial (N : ℕ) (t : TopQuestion d) (B : Slice t.J) :=
  Driver.frame (capped N t) ++ slice B

end GI.RAM.QuarticProjection.SingleExponential.Inflation
