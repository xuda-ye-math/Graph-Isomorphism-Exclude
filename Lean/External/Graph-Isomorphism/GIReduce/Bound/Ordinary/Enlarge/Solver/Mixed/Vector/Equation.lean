module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Vector.Children

@[expose] public section

/-!
# Mixed edges of both forms of a reached linear equation

Every comparison, the denominator probes and the preliminary
request take a single step from the current ordinary frame.
The duplicated frame is a temporary presentation only.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Equation

open GI.Faithful.Ordinary.Elementary GI.Height GI.Tasks
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k A : ℕ} {j : Internal d} {F : Frame j} {hd : 5 ≤ d}
    (x : F.Equation hd k) (hx : x.Inside)
    (models : GI.CFSG.Factors) (outer : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (he : F.Exact)

include hx models outer he in
theorem linear_edges :
    x.source.request.task.LinearEdges F x.source.inside x.live A F :=
  x.source.request.task.principal_edges F x.source.inside x.live
    (Mixed.Source.direct _) he (x.linear_steps hx models outer)

include models outer he in
theorem linear_copy_edges (z : GeneratorCoset F.Fiber) (y : (F.originalFrame z).Equation hd k)
    (hy : y.Inside) :
    y.source.request.task.LinearEdges (F.originalFrame z) y.source.inside y.live A F :=
  y.source.request.task.principal_edges _ y.source.inside y.live
    (Mixed.Source.copy _ z) (F.original_top he z) (linear_copy_steps models outer z y hy)

end GI.Faithful.Ordinary.Frame.Equation
