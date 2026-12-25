module

public import GIReduce.Abelian.Types.Ordinary.Enumeration.LinearPanel
public import GIReduce.Abelian.Types.Ordinary.Enumeration.OrbitReturns

@[expose] public section

/-!
# Active equations from the homogeneous vector service

The principal and orbit panels, both ordinary returns and the
history extension are determined by the structural services and
the existing mixed budget.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Enumeration.Inputs

open GI.Tasks

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}

def ofVectors (X : Tariff.Auxiliary.{1}) (S : Core t hd k)
    (price : Mixed.Budget t e) (ha : 126 ≤ t.a)
    (allotted : Raised.Late.Available t (lateTable t) j)
    (V : VectorService R t e (extended R t e hd k X))
    (A : AttachmentActions R t e hd k X) : Inputs R t e hd k X where
  vector := V
  principal := Linear.runStages X S price ha allotted
  orbit := Orbit.runStages X S price ha allotted
  attachment := A

end GI.Faithful.Ordinary.Frame.Enumeration.Inputs
