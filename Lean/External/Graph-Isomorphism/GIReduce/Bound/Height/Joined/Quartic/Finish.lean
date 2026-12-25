module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Height.Joined.Quartic.Bind
public import GIReduce.Bound.Height.Joined.Quartic.Recover
public import GIReduce.Bound.Height.AlignedTables.Quartic.Common.Ready

@[expose] public section

/-!
# The comparison and the final ordinary call

First filter by agreement on the projected actions. Empty answers
need no ordinary call. Otherwise the existing meeting procedure
solves the residual instance, and we translate back into the full
paired group.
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

variable (l : A.Ready B u)

abbrev accepted (z : Answer l.packet.C.group) :=
  (x.joinLate main estimates h A B ha hb).Correct l →
    values z = l.packet.C.agreeing
      (x.commonCuts main estimates h B hb l.packet.C) l.first l.second

def restoreAccepted (z : Answer l.packet.C.group) :
    Branch.Fragment go (Answer (A.Product B))
      (fun b => x.accepted main estimates h A B ha hb l z →
        (x.joinLate main estimates h A B ha hb).Correct l →
        values b = (x.joinLate main estimates h A B ha hb).expanded u)
      True (20480*F.activeMass true) 0
      ((Stage.exitWork a r.operation).eval (Scales.mk d).F v.measure + fee + fee) 1 := by
  cases z with
  | none =>
    exact Branch.Fragment.locallyDone go none (fun hz hl =>
      hl.rejected (x.commonCuts main estimates h B hb l.packet.C) (hz hl))
  | some z =>
    let g := x.aligned_call go main estimates h B hb l.packet.C l.packet.right z l.second
      ord entry scope grant hd send fee
    exact g.finish (A.restorePair B l.packet.value u l.packet.inside) fee
      (fun _ hr hz hl => hl.restored
        (hr.trans (x.final_intersection main estimates h A B ha hb l hl z (hz hl))))

def finalCall :
    Branch.Fragment go (Answer (A.Product B))
      (fun b => (x.joinLate main estimates h A B ha hb).Correct l →
        values b = (x.joinLate main estimates h A B ha hb).expanded u)
      True (20480*F.activeMass true) 0
      (fee + ((Raised.comparisonWork a p r).eval (Scales.mk d).F j.measure +
        ((Stage.exitWork a r.operation).eval (Scales.mk d).F v.measure + fee + fee)))
      ((Raised.comparisonCalls a p r).eval (Scales.mk d).P j.measure + 1) :=
  let trial := x.commonTrial ord main estimates h B hb l.packet.C l.first l.second
  (Branch.Fragment.afterLocal go (trial.solve ord scope grant.toBudget T)
    (x.accepted main estimates h A B ha hb l)
    (fun f hf hl => trial.solve_exact ord scope grant.toBudget T f
      (x.ready_exact ord main estimates h A B ha hb l hl) ht hp hf)
    (fun f => trial.priced ord scope grant.toBudget T f hd hp)
    (x.restoreAccepted go ord main estimates h A B ha hb entry scope grant hd send fee l)).charge fee

end GI.Faithful.Ordinary.Frame.RowSource
