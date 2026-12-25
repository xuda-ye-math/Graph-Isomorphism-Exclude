module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Height.Joined.Quartic.Finish

@[expose] public section

/-!
# Solving the full expanded comparison

The two table tests are repeated until their actual projections
agree. The final comparison may make one ordinary call. All visits,
including calls on a temporary duplicated frame, are recorded
relative to the original branch.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Simple GI.Height GI.Tasks GI.Bound GI.Faithful.Linked

universe n i

variable {d a e : ℕ} {j v w : Internal d} {F : Frame v} {R : Frame j} {H : Frame w}
    {p : Monomial} {r : Tables.Rates} {c : Rules}
    {D : Branch.{n,i,0}} {y : D.Node}
    (go : D.Calls (fun q : R.Request c => q.val.Reply) y)
    (x : F.RowSource) (ord : ExceptionalOrder.{0} d a)
    (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (h : x.Contains true) (A B : (x.presented true).Side)
    (ha : x.Aligned true A) (hb : x.Aligned true B)
    {u : Perm (F.markCount true)}
    (entry : H.Entry F) (scope : R.Raised F p e)
    (grant : Raised.Grant a p e r c j) (hd : 5 ≤ d) (send : H.Sends D y a)
    (T : Tables.Reduction r d) (ht : T.Correct) (hp : T.Priced) (fee : ℕ)

def afterSettled (z : Option (A.Ready B u)) :
    Branch.Fragment go (Answer (A.Product B))
      (fun b => (x.joinLate main estimates h A B ha hb).Concludes z →
        values b = (x.joinLate main estimates h A B ha hb).expanded u)
      True (20480*F.activeMass true) 0
      (fee + ((Raised.comparisonWork a p r).eval (Scales.mk d).F j.measure +
        ((Stage.exitWork a r.operation).eval (Scales.mk d).F v.measure + fee + fee)))
      ((Raised.comparisonCalls a p r).eval (Scales.mk d).P j.measure + 1) := by
  cases z with
  | none =>
    exact Branch.Fragment.locallyDone go none
      (fun h0 => Eq.symm (show (x.joinLate main estimates h A B ha hb).expanded u = ∅ from h0))
  | some l => exact x.finalCall go ord main estimates h A B ha hb entry scope grant hd send T ht hp fee l

def joinedWork (rounds work exit fee : ℕ) :=
  rounds * (work + fee) + (fee + (work + (exit + fee + fee)))

def joinedCalls (rounds calls : ℕ) := rounds * calls + (calls + 1)

def joinedComparison (u : Perm (F.markCount true)) :
    Branch.Fragment go (Answer (A.Product B))
      (fun b => values b = (x.joinLate main estimates h A B ha hb).expanded u)
      True (20480*F.activeMass true) 0
      (joinedWork (Iteration.count F.degree (F.markCount true))
        ((Raised.comparisonWork a p r).eval (Scales.mk d).F j.measure)
        ((Stage.exitWork a r.operation).eval (Scales.mk d).F v.measure) fee)
      (joinedCalls (Iteration.count F.degree (F.markCount true))
        ((Raised.comparisonCalls a p r).eval (Scales.mk d).P j.measure)) :=
  Branch.Fragment.afterLocal go
    (x.settle ord main estimates h A B ha hb u scope grant.toBudget T fee)
    (x.joinLate main estimates h A B ha hb).Concludes
    (fun f => x.settle_exact ord main estimates h A B ha hb u scope grant.toBudget T fee f ht hp)
    (fun f => x.settle_price ord main estimates h A B ha hb u scope grant.toBudget T fee f hd hp)
    (x.afterSettled go ord main estimates h A B ha hb entry scope grant hd send T ht hp fee)

end GI.Faithful.Ordinary.Frame.RowSource

namespace GI.Faithful.Ordinary.Frame.Stage

open GI.Simple GI.Height GI.Tasks GI.Bound GI.Faithful.Linked

universe n i

variable {d a e : ℕ} {j v w : Internal d} {F : Frame v} {R : Frame j} {H : Frame w}
    {p : Monomial} {r : Tables.Rates} {c : Rules}
    {D : Branch.{n,i,0}} {y : D.Node}
    (go : D.Calls (fun q : R.Request c => q.val.Reply) y)
    (s : F.Stage true) (z : GeneratorCoset (v.cover.group × v.cover.group))
    (ord : ExceptionalOrder.{0} d a)
    (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (entry : H.Entry F) (scope : R.Raised F p e)
    (grant : Raised.Grant a p e r c j) (hd : 5 ≤ d) (send : H.Sends D y a)
    (T : Tables.Reduction r d) (ht : T.Correct) (hp : T.Priced) (fee : ℕ)

def solveExpanded :
    s.Expanded go z (s.joined z main estimates)
      (RowSource.joinedWork (Iteration.count F.degree (F.markCount true))
        ((Raised.comparisonWork a p r).eval (Scales.mk d).F j.measure)
        ((exitWork a r.operation).eval (Scales.mk d).F v.measure) fee)
      (RowSource.joinedCalls (Iteration.count F.degree (F.markCount true))
        ((Raised.comparisonCalls a p r).eval (Scales.mk d).P j.measure)) :=
  (s.source z).joinedComparison go ord main estimates (s.contains z)
    (s.left z) (s.right z) (s.left_aligned z) (s.right_aligned z)
    entry scope grant hd send T ht hp fee (s.twist z)

end GI.Faithful.Ordinary.Frame.Stage
