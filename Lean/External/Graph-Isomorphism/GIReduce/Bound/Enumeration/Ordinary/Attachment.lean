module

public import GIReduce.Bound.Enumeration.Ordinary.Projected
public import GIReduce.Vector.Homogeneous.Quartic.Attachment.After
public import GIReduce.Vector.Homogeneous.Quartic.Attachment.Return
public import GIReduce.Vector.Homogeneous.Quartic.Attachment.Pullback
public import GIReduce.Abelian.Preliminary.Enumeration.GeneralPair.AllCases

@[expose] public section

/-!
# Simultaneous preliminary attachment after a split
-/

noncomputable section

namespace GI.Abelian.Types.Projection.Rows

open GI.Abelian.Preliminary GI.Faithful

variable {G I : Type} [Group G] {H : Subgroup G} {m w : ℕ}
    {Q : Subgroup (Equiv.Perm (Fin m))} {p : Projection H Q}
    (S : p.Rows I) [Fintype I] [AttachmentOrder I] (T : G →* Equiv.Perm (Fin w))

namespace Roster

open GI.Service GI.Tasks GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
  GI.Faithful.Ordinary.Frame.Enumeration

universe i

variable {S} (B : S.Roster) [DecidableEq I] [H.Normal]
    {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)] (D : S.Factors K)
    (hs : D.Supported T) (hr : ∀ i, listGroup B.hidden = (D.project i).ker)
    {V : Type} [Group V] (f : V →* S.group) (s : List V)
    (hs₀ : listGroup s = ⊤) (hf : Function.Surjective (S.outer.comp f))
    {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}
    {q : Rules} (core : Core t hd k) (budget : Bounds t e (lateTable t) q)
    (large : 126 ≤ t.a) (hg : GammaHat d D.Ambient)
    (equiv : ∀ i j, Nonempty (K i ≃* K j)) (U : Numbered d m Q)
    {v : I → ℕ} (adm : ∀ i, Admissible (K i) (v i)) (pos : 1 ≤ total v)
    {X : Tariff.Auxiliary.{i}} {node : Mixed.Ticket R e ⊕ X.Job}
    (go : Mixed.Respond R t e X node)
    (reach : Mixed.Reached R e (state K v Q w (m + Fintype.card I * w) m))
    (hl : (Mixed.family R e X).label node = (state K v Q w (m + Fintype.card I * w) m).label)
    (hmLocal : total v ≤ 2 * R.maxLog)
    (hm : (Mixed.family R e X).mass node = total v)
    (c : GeneratorCoset S.group) {gate : Prop} (hc : gate → c.solutions = S.solutions)

def enumerationRun : GeneralCenters.Conditional go (B.test T f s c) gate (m + Fintype.card I * w)
    (GeneralCenters.reserve (work t j)) (GeneralCenters.reserve (calls t j)) :=
  (B.valid T D hs hr).enumerationAllCases (B.chartGens T) (B.chartGens_eq T) hg (B.test T f s c)
    (B.layout T) (B.chart_view T) (Nat.le_add_right _ _) (B.linked T D hs hr) (B.bounded T)
    D.moves D.top_onto equiv U core budget large adm pos go reach hl hmLocal
    (fun h => B.right_full T D hs hr f s c (hc h))
    (fun _ => B.common T D hs hr f s c hs₀ hf) hm

end Roster

end GI.Abelian.Types.Projection.Rows

namespace GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment

open GI.Tasks GI.Abelian.Preliminary GI.FiniteAlgebra.Transport

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}
    {q : Rules} (a : FullAttachment R t e)

abbrev Projected := Tables.Answer (a.parent.problem.visible a.system).range

def projectedGood : a.Projected → Prop
  | none => a.parent.pair.solutions = ∅
  | some c => c.solutions = Matches (a.parent.problem.newBlocks a.system)
      (a.parent.problem.projectEntries a.system a.cells)

abbrev Callback (hd : 5 ≤ d) (k : ℕ) :=
  Mixed.Respond R t e (extended R t e hd k (fullAttachments R t e)) (.inr (.inr (.inr a)))

variable (S : Core t hd k) (budget : Bounds t e (lateTable t) q)
    (large : 126 ≤ t.a) (small : total a.weights ≤ 2 * R.maxLog)
    (go : a.Callback hd k) (h : a.gate)

theorem projected_correct (f : R.ShortAnswers t.rules)
    (hf : ValidShort f (a.projectedProgram S budget h)) :
    a.projectedGood ((a.projectedProgram S budget h).run f) := by
  cases he : (a.projectedProgram S budget h).run f with
  | none => exact a.projectedProgram_reject S budget h f hf he
  | some c =>
    have ht := a.projectedProgram_exact S budget h f hf
    rw [he] at ht
    exact ht

abbrev degree :=
  a.parent.top + Fintype.card a.labels + Fintype.card a.labels * a.parent.width

variable (c : GeneratorCoset (a.parent.problem.visible a.system).range)

def compare : GeneralCenters.Conditional go
    (a.parent.problem.syncTest a.system a.base a.parent.pair a.relations h.2 a.cells h.1 c)
    (a.projectedGood (some c)) a.degree (GeneralCenters.reserve (work t j))
    (GeneralCenters.reserve (calls t j)) := by
  let A := a.parent.problem
  let D := A.baseFactors a.system a.base a.parent.pair
  let B := A.roster a.system a.base a.relations h.2 a.parent.pair
  have hi : ∀ i j, Nonempty (A.fullFactors a.system a.base i ≃* A.fullFactors a.system a.base j) :=
    fun _ _ => ⟨MulEquiv.refl _⟩
  have hl : a.profile.label = (A.visibleState a.system a.base).label :=
    congrArg (fun x => x.label) a.visible_eq.symm
  exact B.enumerationRun (A.baseView a.system a.base) D
    (A.baseView_supported a.system a.base a.parent.pair)
    (A.roster_hidden a.system a.base a.relations h.2 a.parent.pair)
    (A.diagonal a.system a.base a.parent.pair) a.parent.frame.gens a.parent.frame.generated
    (A.diagonal_onto a.system a.base a.parent.pair) S budget large
    (A.sync_class a.system a.base a.parent.pair) hi (A.projectNumbered a.system)
    a.admissible a.positive go a.visible_reached hl small rfl
    (A.restored a.system a.base a.cells h.1 c)
    (fun hc => A.restored_exact a.system a.base a.cells h.1 c hc)

def onSuccess : Branch.After go (a.projectedGood (some c))
    (GeneralCenters.reserve (work t j)) (GeneralCenters.reserve (calls t j)) :=
  Branch.After.finish go (a.compare S budget large small go h c)
    (fun ans => (a.parent.problem.syncReply a.system a.base a.parent.pair a.relations h.2
      a.cells h.1 c ans).data)
    (fun hc ans ha _ => a.parent.problem.syncReply_good a.system a.base a.parent.pair
      a.relations h.2 a.cells h.1 c hc ans ha)

def afterProjection (z : a.Projected) : Branch.After go (a.projectedGood z)
    (GeneralCenters.reserve (work t j)) (GeneralCenters.reserve (calls t j)) :=
  match z with
  | none => Branch.After.stop go (none : a.parent.frame.Raw)
      (fun he _ => ⟨(show a.parent.pair.solutions = ∅ from he).symm,
        fun _ hv => by contradiction⟩)
  | some c => a.onSuccess S budget large small go h c

def readyAction : Branch.Action go (work t j) (calls t j) :=
  Branch.After.bind go (a.projectedProgram S budget h) a.projectedGood
    (a.projected_correct S budget h) (a.projectedProgram_priced S budget h)
    (a.afterProjection S budget large small go h)

def action : Branch.Action go (work t j) (calls t j) := by
  classical
  exact if ha : a.gate then a.readyAction S budget large small go ha
    else Branch.After.immediate go (none : a.parent.frame.Raw) (fun he => (ha he).elim)

include h in
theorem action_on_good :
    a.action S budget large small go = a.readyAction S budget large small go h := by
  rw [action,dite_eq_left h]

include h in
theorem body_on_good :
    (a.action S budget large small go).body =
      (a.projectedProgram S budget h).bind (fun z =>
        (a.afterProjection S budget large small go h z).body) := by
  rw [a.action_on_good S budget large small go h]
  rfl

include h in
theorem visits_on_good (f : R.ShortAnswers t.rules) :
    (a.action S budget large small go).visits f =
      (a.afterProjection S budget large small go h
        ((a.projectedProgram S budget h).run f)).visits f := by
  rw [a.action_on_good S budget large small go h]
  rfl

theorem copies_at_root (a : FullAttachment R t e) :
    GI.Abelian.Preliminary.total a.weights ≤ 2 * R.maxLog :=
  a.mass_eq.le.trans a.parent.localMass

def actions (R : Frame j) (S : Core t hd k) (budget : Bounds t e (lateTable t) q)
    (large : 126 ≤ t.a)
    (localBound : ∀ a : FullAttachment R t e, total a.weights ≤ 2 * R.maxLog) :
    AttachmentActions R t e hd k (fullAttachments R t e) :=
  fun a go => action a S budget large (localBound a) go

end GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment
