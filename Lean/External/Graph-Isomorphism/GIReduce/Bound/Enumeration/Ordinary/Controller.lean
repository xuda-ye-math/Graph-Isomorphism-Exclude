module

public import GIReduce.Bound.Enumeration.Ordinary.Top.Service
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Controller
public import GIReduce.Bound.Height.Joined.Quartic.Supplier

@[expose] public section

/-!
# The mixed controller and its work bound

The existing structural services and top-level rate plan are kept
unchanged. Every one of the four continuations is paid at its input
size. The common root allowance includes both possible presentations
of an equation and the inherited structural charges.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Enumeration

open GI.Bound GI.Simple GI.Height GI.Tasks GI.Faithful.Inflated

variable {d k e : ℕ} {hd : 5 ≤ d} {j u : Internal d} {R : Frame j} {F : Frame u}
    {t : Raised.Plan}

export GI.Faithful.Ordinary.Frame.Quartic (Coverage topRate Core Supplier localCalls jobs calls lateTable compareRate supplier)

namespace Core

export GI.Faithful.Ordinary.Frame.Quartic.Core (kit scope ports sends)

end Core

namespace Coverage

export GI.Faithful.Ordinary.Frame.Quartic.Coverage (plan width prepare install localRate retained activeRate installed)

end Coverage

abbrev work (t : Raised.Plan) (j : Internal d) :=
  t.rules.prices.work.eval (GI.Enumeration.workScale d) j.measure

def localWork (c : Rules) (j : Internal d) := c.prices.work.eval (GI.Enumeration.workScale d) j.measure

theorem previous_work (hd : 5 ≤ d) (q : Rules) (j : Internal d) :
    Raised.Late.work q j ≤ localWork q j :=
  GI.Enumeration.old_eval_le hd _ _

end GI.Faithful.Ordinary.Frame.Enumeration

namespace GI.Faithful.Ordinary.Frame.Enumeration

open GI.Bound GI.Simple GI.Tasks

variable {d k e : ℕ} {hd : 5 ≤ d} {j u : Internal d} {R : Frame j} {F : Frame u}
    {t : Raised.Plan} {table q : Rules}

structure Bounds (t : Raised.Plan) (e : ℕ) (table q : Rules) : Prop
    extends Coverage t e table q where
  topWork : ∀ {d : ℕ} (j : Internal d), localWork (topRate t q) j ≤ localWork t.other j

namespace Bounds

private theorem left (j : Internal d) (c b : Rules) :
    localWork c j ≤ localWork (c.pool b) j :=
  (Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ (GI.Enumeration.work_pos d)
    ((by decide : 2 ≤ 16).trans j.min_measure))

private theorem right (j : Internal d) (c b : Rules) :
    localWork b j ≤ localWork (c.pool b) j :=
  (Nat.le_add_left _ _).trans (Monomial.plus_eval _ _ (GI.Enumeration.work_pos d)
    ((by decide : 2 ≤ 16).trans j.min_measure))

theorem extend (h : Bounds t e table q) (extra : Rules) :
    Bounds {t with other := t.other.pool extra} e table q where
  toCoverage := h.toCoverage.extend extra
  topWork j := (h.topWork j).trans (left j _ _)

theorem installed (t : Raised.Plan) (table q : Rules)
    (p : Mixed.Budget t e) (s : sparseExponent t.a 0 + 2 ≤ e) :
    Bounds (Coverage.install t table q) e table q where
  toCoverage := Coverage.installed t table q p s
  topWork j :=
    (right j (Raised.Late.tariff t table) (topRate t q)).trans
      ((right j (Coverage.activeRate t) _).trans (right j t.other _))

theorem plan (t : Raised.Plan) (table q : Rules) :
    Bounds (Coverage.plan t table q) (Coverage.width t) table q :=
  installed (Coverage.prepare t) table q (Mixed.prepared t (Nat.le_add_right _ 2)) le_rfl

end Bounds

/-- A local calculation on an exact presentation. Confinement is needed
for the full query, including continuations receiving invalid replies. -/
abbrev ConfinedEquations (hd : 5 ≤ d) (k : ℕ) (q : Rules) :=
  ∀ {u : Internal d} (F : Frame u), F.Exact →
    {D : EquationTop F hd k q q.prices.work q.prices.calls //
      ∀ x z, Raised.TopService.Confined (D.run x z)}

open Raised.TopService in
def promoteTop (h : Bounds t e table q) (scope : R.Raised F (copySize.substitute t.domain) t.depth)
    (D : EquationTop F hd k q q.prices.work q.prices.calls)
    (inside : ∀ x z, Confined (D.run x z)) :
    Raised.TopService R F t.rules hd k (localWork t.other j) (localCalls t.other j) where
  run x z :=
    promote scope ((h.confined j).toRulesWithin.trans (t.other_within j)) (D.run x z) (inside x z)
  valid x z f hf := by
    obtain ⟨g,hr,_,_,hv⟩ := simulate scope
      ((h.confined j).toRulesWithin.trans (t.other_within j)) f (D.run x z) (inside x z)
    rw [hr]
    exact D.valid x z g (hv hf)
  priced x z f := by
    obtain ⟨g,_,hw,hc,_⟩ := simulate scope
      ((h.confined j).toRulesWithin.trans (t.other_within j)) f (D.run x z) (inside x z)
    rw [hw,hc]
    have hm := scope.measure.trans
      (((copySize.substitute t.domain).work_eval (sc := Scales.mk d)
        ((by decide : 2 ≤ 5).trans hd) _).trans (GI.Enumeration.old_eval_le hd _ _))
    obtain ⟨workBound,callBound⟩ := D.priced x z g
    constructor
    · apply le_trans _ (h.topWork j)
      change _ ≤ (q.prices.work.substitute (copySize.substitute t.domain).asWork).eval _ _
      rw [Monomial.substitute_eval]
      exact workBound.trans (q.prices.work.mono_size _ hm)
    · apply le_trans _ (h.confined j).localCalls
      change _ ≤ (q.prices.calls.substitute (copySize.substitute t.domain)).eval _ _
      rw [Monomial.substitute_eval]
      exact callBound.trans (q.prices.calls.mono_size _ scope.measure)

def raisedTop (h : Bounds t e table q) (T : ConfinedEquations hd k q) (he : F.Exact)
    (scope : R.Raised F (copySize.substitute t.domain) t.depth) :
    Raised.TopService R F t.rules hd k (localWork t.other j) (localCalls t.other j) :=
  promoteTop h scope (T F he).val (T F he).property

end GI.Faithful.Ordinary.Frame.Enumeration

namespace GI.Faithful.Ordinary.Frame.Enumeration

open GI.Bound GI.Simple GI.Tasks GI.Faithful.Ordinary.Elementary

universe i

variable {d k e : ℕ} {hd : 5 ≤ d} {j u : Internal d} {R : Frame j} {F : Frame u}
    {t : Raised.Plan} {table top : Rules}

variable {X : Tariff.Auxiliary.{i}} (S : Core t hd k) (h : Coverage t e table top)
    (y : Mixed.Ticket R e) (go : Mixed.Respond R t e X (.inl y))
    (linear : (LinearSolver.jobs R t e hd k).Inclusion X)
    (orbit : (OrbitSolver.jobs R t e hd k).Inclusion X)

variable [method : GI.Vector.Affine.Job.Seed.Policy d]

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

end GI.Faithful.Ordinary.Frame.Enumeration

namespace GI.Faithful.Ordinary.Frame.Enumeration

open GI.Bound GI.Simple GI.Tasks

variable {d k e : ℕ} {hd : 5 ≤ d} {j u : Internal d} {R : Frame j}
    {t : Raised.Plan} {table q : Rules}

theorem single_work (t : Raised.Plan) (j u : Internal d) (hd : 5 ≤ d)
    (hm : u.measure ≤ t.domain.asWork.eval (Scales.mk d).F j.measure) :
    Raised.oneWork j u t.a t.rates t.domain (localWork t.other j) ≤
      t.singleWork.eval (GI.Enumeration.workScale d) j.measure := by
  have h2 := (by decide : 2 ≤ 16).trans j.min_measure
  have hf := GI.Enumeration.work_pos d
  have hs := Stage.local_work t.a t.rates u
  apply le_trans _ (Monomial.plus_eval _ _ hf h2)
  apply Nat.add_le_add_left
  apply le_trans _ (Monomial.plus_eval _ _ hf h2)
  rw [Monomial.substitute_eval]
  apply le_trans _ (Nat.add_le_add
    ((Stage.rowsWork t.a t.rates).monotone (GI.Enumeration.old_work_le hd)
      (hm.trans (GI.Enumeration.old_eval_le hd _ _)))
    (GI.Enumeration.old_eval_le hd (Raised.comparisonWork t.a t.domain t.rates) j.measure))
  omega

theorem total_work (t : Raised.Plan) (F : Frame u) (j : Internal d) (hd : 5 ≤ d)
    (hm : u.measure ≤ t.domain.eval (Scales.mk d).P j.measure) :
    Raised.setupCost u t.b (t.fee.eval (Scales.mk d).F u.measure) + (7+6*F.taskMass) *
      Raised.oneWork j u t.a t.rates t.domain (localWork t.other j) ≤ work t j := by
  have hw := hm.trans (t.domain.work_eval (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _)
  have hq := hw.trans (GI.Enumeration.old_eval_le hd _ _)
  apply le_trans _ (Monomial.plus_eval _ _ (GI.Enumeration.work_pos d)
    ((by decide : 2 ≤ 16).trans j.min_measure))
  rw [Monomial.substitute_eval, Monomial.product_eval]
  refine Nat.add_le_add ?_ (Nat.mul_le_mul (Raised.Plan.number F hq) (single_work t j u hd hw))
  apply le_trans _ ((Router.work t.b t.a t.rates t.fee).monotone (GI.Enumeration.old_work_le hd) hq)
  exact (Nat.le_add_right _ _).trans (Router.total F t.b t.a t.rates t.fee)

variable (S : Core t hd k) (h : Bounds t e table q) (T : ConfinedEquations hd k q)

/-- Auxiliary addresses include both kinds of active equation. They
can also contain the arbitrary relative groups produced by a split. -/
structure Addresses (R : Frame j) (t : Raised.Plan) (e : ℕ) (hd : 5 ≤ d) (k : ℕ) where
  X : Tariff.Auxiliary.{1}
  linear : (Elementary.LinearSolver.jobs R t e hd k).Inclusion X
  orbit : (OrbitSolver.jobs R t e hd k).Inclusion X
  run : ∀ z (go : Mixed.Respond R t e X (.inr z)), Branch.Action go (work t j) (calls t j)

variable [method : GI.Vector.Affine.Job.Seed.Policy d]

/-- In both ordinary presentations the scope of the raised top is
derived from the actual path to this ticket. -/
def regular (C : Addresses R t e hd k) (y : Mixed.Ticket R e)
    (go : Mixed.Respond R t e C.X (.inl y))
    (P : Supplier go S table y.frame) : Branch.Action go (work t j) (calls t j) :=
  let scope := S.scope h.paths y
  let H := S.ports h.paths y C.X
  let D := remaining S h.toCoverage y go C.linear C.orbit P
  let A := raisedTop h T y.exact (scope.after y.frame.selfScope)
  let V := fun z => raisedTop h T (y.frame.original_top y.exact z)
    (scope.after (y.frame.copyScope z))
  let L := (S.kit j).pick scope H D A V
  let fee := t.fee.eval (Scales.mk d).F y.job.measure
  (Raised.action S.affine S.bounded fee L rfl rfl rfl (fun _ h => h)).widen go
    (total_work t y.frame j hd scope.measure) (t.calls y.frame j scope.measure)

/-- Algorithms required at a single node, with recursive results
available only through its permitted outgoing edges. -/
structure Handlers (R : Frame j) (S : Core t hd k) (e : ℕ) (table : Rules)
    extends Addresses R t e hd k where
  compare : ∀ (y : Mixed.Ticket R e) (go : Mixed.Respond R t e X (.inl y)),
    Supplier go S table y.frame

variable (L : Handlers R S e table)

def actions : ∀ x (go : Mixed.Respond R t e L.X x),
    Branch.Action go (work t j) (calls t j)
  | .inl y, go => regular S h T L.toAddresses y go (L.compare y go)
  | .inr z, go => L.run z go

def program : (Mixed.family R e L.X).Program (fun z : R.Request t.rules => z.val.Reply) where
  expand x go := (actions S h T L x go).body
  visits x go := (actions S h T L x go).visits

theorem program_correct : (program S h T L).Correct (fun z y => z.val.Good y) :=
  fun x go => (actions S h T L x go).valid

theorem program_balanced : (program S h T L).Balanced :=
  fun x go => (actions S h T L x go).balanced

theorem program_priced : (program S h T L).Priced (work t j) (calls t j) :=
  ⟨fun x go => (actions S h T L x go).localCost,
    fun x go => (actions S h T L x go).requests⟩

def execution (he : R.Exact) (hm : 0 < R.taskMass) : R.Execution t.rules where
  B := Mixed.family R e L.X
  root := .inl (Mixed.Ticket.initial R he hm)
  label := rfl
  mass := rfl
  result := rfl
  good _ h := h
  program := program S h T L

end GI.Faithful.Ordinary.Frame.Enumeration
