module

public import GIReduce.Bound.Ordinary.Elementary.Aggregate
public import GIReduce.Bound.Height.Align.Leftover

@[expose] public section

/-!
# The solvable return at the height witness

The upper paired report is the output of the late perfect stage.
Solve the entire remaining abelian comparison in one dialogue over
the original frame, retaining its correlations.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Layer GI.Faithful.Inflated GI.Faithful.Ordinary.Elementary

variable {d k b : ℕ} {j : Internal d} (F : Frame j) (ht : F.Exact)
    (hd : 5 ≤ d) (A : AffineSolver d k) (ha : A.Priced b) (z : (j.single hd).Pairs)

def abelianSeries : Series F.leftover (F.partSlice (some false)) :=
  Series.abelian _ _ F.leftover_above F.leftover_abelian

def abelianPairs : Call.Tree F hd k (j.single hd).Pairs :=
  Series.walk ht F.leftover_inside A ha z F.leftover_full F.abelianSeries

variable (f : Call.Answers F hd k)

theorem abelianPairs_valid (hz : (j.single hd).Valid F.leftover z)
    (hf : ∀ q ∈ (F.abelianPairs ht hd A ha z).requests f, q.Good (f q)) :
    (j.single hd).Valid (F.partSlice (some false)) ((F.abelianPairs ht hd A ha z).run f) :=
  Series.valid ht F.leftover_inside A ha z F.leftover_full F.abelianSeries f hz hf

theorem abelianPairs_short (hz : (j.single hd).ShortList z) :
    (j.single hd).ShortList ((F.abelianPairs ht hd A ha z).run f) :=
  Series.short ht F.leftover_inside A ha z F.leftover_full F.abelianSeries f hz

theorem abelianPairs_product :
    (((F.abelianPairs ht hd A ha z).requests f).map Call.order).prod ≤
      Nat.card ((F.partSlice (some false)).factor F.leftover) :=
  Series.product ht F.leftover_inside A ha z F.leftover_full F.abelianSeries f

theorem abelianPairs_count :
    ((F.abelianPairs ht hd A ha z).requests f).length *
      (d+2+Nat.clog 2 (j.single hd).measure)^k ≤
        Nat.log 2 (Nat.card ((F.partSlice (some false)).factor F.leftover)) :=
  Series.count ht F.leftover_inside A ha z F.leftover_full F.abelianSeries f

theorem abelianPairs_price :
    (F.abelianPairs ht hd A ha z).localCost f ≤
      (Series.price b).eval (Scales.mk d).F j.measure :=
  Series.priced ht F.leftover_inside A ha z F.leftover_full F.abelianSeries f

end GI.Faithful.Ordinary.Frame
