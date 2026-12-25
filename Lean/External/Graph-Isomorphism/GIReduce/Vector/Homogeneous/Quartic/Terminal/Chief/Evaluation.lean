module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Evaluation
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Local

@[expose] public section

/-!
# Prime-field line tests on a relative coordinate

The quotient bound follows from the given kernel condition. Return
the complete line transporter using the original permutation domain,
then pass to the original scalar recovery and relative compression.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Coordinate.Chart.Action.Formal

open GI.FiniteAlgebra GI.Position.Batches GI.Position.Batches.Mixed Module
open scoped GI.Position.Batches.Evaluation

variable {p d t ℓ k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : Chart N} {i : Fin C.count}
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {X G ι : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
    {A : C.Action i F V} {Y : Layout G X ι}
    (D : A.Formal ⊤ Y ℓ) [DecidableEq P] [DecidableEq G] [Finite G]
    [Algebra (ZMod p) F] (e : Basis (Fin k) (ZMod p) F)
    (hl : 0 < ℓ) (hd : d.factorial ≤ 2^ℓ)

open GI.Primitive

def evaluationRelativeLines (h : D.Respects) (v w : V) :
    Dispatch.Result (A.lines v w) 0 (localRequestBound (Fintype.card X) ℓ) :=
  D.evaluationLinesOfGamma e hl hd (D.relativeBound h).gamma v w

def evaluationRelativeEntry [DecidableEq F] [Finite F]
    (h : D.Respects) (x : N.VectorPair) :
    C.Local x i (localRequestBound (Fintype.card X) ℓ + D.n + (k+1)^30) :=
  C.relativeDispatch x i (A.recover D.basis e x
    (D.evaluationRelativeLines e hl hd h (A.π x.source) (A.π x.target)))

end GI.Vector.Affine.Frame.Coordinate.Chart.Action.Formal

