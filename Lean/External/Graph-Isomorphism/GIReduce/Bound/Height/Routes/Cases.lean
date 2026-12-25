module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Height.Routes.Early

@[expose] public section

/-!
# Routing every request in the two-stage tree

All four kinds of final upper problems use their own top test. The
early rows use the bilateral enlargement algorithm. The two families
of late rows and elementary calls retain their original frames.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound

variable {d a k : ℕ} {j : Internal d} {F : Frame j} {ht : F.Exact}
    {hd : 5 ≤ d} {c : Rules} {r : Tables.Rates}
    (ord : ExceptionalOrder.{0} d a) (models : GI.CFSG.Factors)
    (T : Tables.Reduction r d) (hT : T.Correct) (hp : T.Priced)
    (U : Stage.Resources a r c j) (recursiveCalls : F.Recalls ht hd k c)

def routeLayer : (q : F.Remaining ht hd k) →
    Route a r recursiveCalls q.Reply q.Good q.allowance q.equations
  | .direct (.layer .upper) =>
    Route.upper U recursiveCalls F.direct F.direct_edge (by decide)
  | .direct (.layer (.paired w y)) =>
    Route.upper U recursiveCalls _ (F.paired_edge ((F.lateStage ht).pack w y)) (by decide)
  | .direct (.layer (.rows w)) =>
    Route.forward a r recursiveCalls (.late w) (by exact (zero_add _).symm.le) le_rfl
  | .direct (.affine q) =>
    Route.forward a r recursiveCalls (.affine q) le_rfl le_rfl
  | .rows w => Route.early ord models T hT hp U recursiveCalls w
  | .double z (.layer .upper) =>
    Route.upper U recursiveCalls _ (F.copy_direct_edge z) (by decide)
  | .double z (.layer (.paired w y)) =>
    let s := (F.originalFrame z).lateStage (F.original_top ht z)
    Route.upper U recursiveCalls _ (F.copy_paired_edge z (s.pack w y)) (by decide)
  | .double z (.layer (.rows w)) =>
    Route.forward a r recursiveCalls (.lateCopy z w) (by exact (zero_add _).symm.le) le_rfl
  | .double z (.affine q) =>
    Route.forward a r recursiveCalls (.affineCopy z q) le_rfl le_rfl

end GI.Faithful.Ordinary.Frame
