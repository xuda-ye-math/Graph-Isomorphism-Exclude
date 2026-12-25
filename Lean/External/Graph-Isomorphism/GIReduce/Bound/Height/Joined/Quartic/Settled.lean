module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Height.AlignedTables.Initial
public import GIReduce.Bound.Height.Joined.Quartic.Packet
public import GIReduce.Bound.Height.AlignedTables.Quartic.Iteration.Width

@[expose] public section

/-!
# Stabilizing both independent row projections

Run the initial comparison and the two side tests at each rank.
The controller uses the same top service on every trial. Its query
count and cost also cover replies which fail the advertised tests.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Height GI.Bound GI.Faithful.Linked

variable {d a e : ℕ} {j v : Internal d} {F : Frame v} {R : Frame j}
    {p : Monomial} {r : Tables.Rates} {c : Rules}
    (x : F.RowSource) (ord : Simple.ExceptionalOrder.{0} d a)
    (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (h : x.Contains true) (A B : (x.presented true).Side)
    (ha : x.Aligned true A) (hb : x.Aligned true B)
    (u : Perm (F.markCount true)) (scope : R.Raised F p e)
    (U : Raised.Budget a p e r c j) (T : Tables.Reduction r d) (fee : ℕ)

def settle : R.ShortProgram c (Option (A.Ready B u)) :=
  Iteration.fixed A B u (x.initialTrial ord A B u)
    (x.firstTrial ord main estimates h A B ha) (x.secondTrial ord main estimates h A B hb)
    ord scope U T fee

variable (f : R.ShortAnswers c)

theorem settle_exact (ht : T.Correct) (hp : T.Priced)
    (hf : ValidShort f (x.settle ord main estimates h A B ha hb u scope U T fee)) :
    (x.joinLate main estimates h A B ha hb).Concludes
      ((x.settle ord main estimates h A B ha hb u scope U T fee).run f) :=
  Iteration.fixed_exact A B u (x.initialTrial ord A B u)
    (x.firstTrial ord main estimates h A B ha) (x.secondTrial ord main estimates h A B hb)
    ord scope U T fee f (x.joinLate main estimates h A B ha hb)
    (x.initial_exact ord A B u)
    (x.firstTrial_exact ord main estimates h A B ha hb)
    (x.secondTrial_exact ord main estimates h A B ha hb) ht hp hf

theorem settle_price (hd : 5 ≤ d) (hp : T.Priced) :
    (x.settle ord main estimates h A B ha hb u scope U T fee).localCost f ≤
      Iteration.count F.degree (F.markCount true) *
        ((Raised.comparisonWork a p r).eval (Scales.mk d).F j.measure + fee) ∧
    ((x.settle ord main estimates h A B ha hb u scope U T fee).requests f).length ≤
      Iteration.count F.degree (F.markCount true) *
        (Raised.comparisonCalls a p r).eval (Scales.mk d).P j.measure :=
  Iteration.fixed_price A B u (x.initialTrial ord A B u)
    (x.firstTrial ord main estimates h A B ha) (x.secondTrial ord main estimates h A B hb)
    ord scope U T fee f hd hp

end GI.Faithful.Ordinary.Frame.RowSource
