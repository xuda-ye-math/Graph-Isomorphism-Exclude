module

public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Core

@[expose] public section

/-!
# Four continuations on a reached ordinary ticket

A comparison of expanded rows suffices for both late branches. The
restoration calls go to reached ordinary children. The two forms of
an active equation use the linear and orbit addresses of the same
mixed tree, including when a duplicate presents the equation.
-/

open scoped GI.Vector.Affine.Job.Seed.DirectTables

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Simple GI.Tasks GI.Faithful.Ordinary.Elementary

universe n i

variable {d k e : ℕ} {hd : 5 ≤ d} {j u : Internal d} {R : Frame j} {F : Frame u}
    {t : Raised.Plan} {table top : Rules}

/-- Only the expanded intersection needs a supplied algorithm.
The answer is restored on both of its original sides below. -/
abbrev Supplier {D : GI.Tasks.Branch.{n,i,0}} {z : D.Node}
    (go : D.Calls (fun q : R.Request t.rules => q.val.Reply) z)
    (S : Core t hd k) (table : Rules) (F : Frame u) :=
  ∀ {v : Internal d} (H : Frame v) (he : H.Exact), F.Entry H →
    R.Raised H (Raised.Late.domain t) t.depth →
    ∀ w : GeneratorCoset (v.cover.group × v.cover.group),
      let s := H.lateStage he
      s.Expanded go w (s.joined w S.models S.estimates)
        (Raised.Late.work table j) (Raised.Late.calls table j)

variable {X : Tariff.Auxiliary.{i}} (S : Core t hd k) (h : Coverage t e table top)
    (y : Mixed.Ticket R e) (go : Mixed.Respond R t e X (.inl y))
    (linear : (LinearSolver.jobs R t e hd k).Inclusion X)
    (orbit : (OrbitSolver.jobs R t e hd k).Inclusion X)

/-- An edge for a principal question carries a homogeneous or preliminary
job. The nonprincipal case instead attaches its measured orbit chart. -/
def equation (entry : y.frame.Entry F) (he : F.Exact)
    (scope : R.Raised F (OrbitSolver.domain t) t.depth)
    (x : F.Equation hd k)
    (edges : x.Inside → LinearSolver.Edges (b := e) (P := y.frame) x) :
    x.Part go (localWork t.other j) (localCalls t.other j) := by
  let lp := LinearSolver.trackedPorts (Mixed.included (.inl y) linear) y.reached rfl he scope x edges
  let op := OrbitSolver.trackedPorts (Mixed.included (.inl y) orbit)
    S.models S.estimates S.order h.sparse y.reached rfl entry he scope x
  have hl := (h.linear j).charge hd scope.measure
  have ho := (h.orbit j).charge hd scope.measure
  let part := x.raisedContinuation he (LinearSolver.support t.rates u)
    S.tables scope (h.linear j).root go lp S.correct S.priced hl.1 hl.2
  exact (x.raisedShape he (OrbitSolver.localSupport t.rates OrbitSolver.classifiedExponent u)
    S.tables S.models.aut scope (h.orbit j).root go S.correct S.priced op
    ho.1 ho.2 part).price (previous_work hd _ _) le_rfl

variable (P : Supplier go S table y.frame)

def remaining :
    RemainingCases go y.frame y.exact hd k (localWork t.other j) (localCalls t.other j) where
  late w :=
    let s := y.frame.lateStage y.exact
    let scope := S.scope h.paths y
    let hs := scope.after y.frame.selfScope
    let a := P y.frame y.exact y.frame.direct_entry hs w
    let available := h.late j
    (direct_late go S.order S.models scope available.permit (Core.sends h.paths y X) w
      (s.joined w S.models S.estimates) a (t.fee.eval (Scales.mk d).F y.job.measure)).price
        ((available.cost hd hs).trans (previous_work hd _ _)) available.count
  lateCopy z w :=
    let K := y.frame.originalFrame z
    let hk := y.frame.original_top y.exact z
    let s := K.lateStage hk
    let scope := S.scope h.paths y
    let hs := scope.after (y.frame.copyScope z)
    let a := P K hk (y.frame.duplicate_entry z) hs w
    let available := h.late j
    (duplicate_late go S.order S.models scope available.permit (Core.sends h.paths y X) z w
      (s.joined w S.models S.estimates) a
        (t.fee.eval (Scales.mk d).F (y.frame.originalPair z).measure)).price
          ((available.cost hd hs).trans (previous_work hd _ _)) available.count
  active x :=
    equation S h y go linear orbit y.frame.direct_entry y.exact
      ((S.scope h.paths y).after y.frame.selfScope) x
      (fun hx => x.linear_edges hx S.models S.estimates y.exact)
  activeCopy z x :=
    equation S h y go linear orbit (y.frame.duplicate_entry z) (y.frame.original_top y.exact z)
      ((S.scope h.paths y).after (y.frame.copyScope z)) x
      (Equation.linear_copy_edges S.models S.estimates y.exact z x)

end GI.Faithful.Ordinary.Frame.Quartic
