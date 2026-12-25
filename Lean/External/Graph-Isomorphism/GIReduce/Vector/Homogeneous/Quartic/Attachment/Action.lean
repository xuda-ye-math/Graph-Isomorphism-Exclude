module

public import GIReduce.Vector.Homogeneous.Quartic.Attachment.After
public import GIReduce.Vector.Homogeneous.Quartic.Attachment.Return
public import GIReduce.Vector.Homogeneous.Quartic.Attachment.Run
public import GIReduce.Vector.Homogeneous.Quartic.Projected.Program
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Actions

@[expose] public section

/-!
# Full preliminary actions after a homogeneous split

The projected table and the independent rows use the same visible
joint top. A successful top answer determines the two input cosets.
The comparison runs on the full stabilizer images, with unrestricted
left coordinate projections, followed by the simultaneous pullback.

The outer guard totalizes the family on malformed addresses. It is
transparent whenever the preceding probe and cells are correct.
All inner prices are uniform in the projected answer.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic.FullAttachment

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
  exact B.run (A.baseView a.system a.base) D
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

def actions (R : Frame j) (S : Core t hd k) (budget : Bounds t e (lateTable t) q)
    (large : 126 ≤ t.a)
    (localBound : ∀ a : FullAttachment R t e, total a.weights ≤ 2 * R.maxLog) :
    AttachmentActions R t e hd k (fullAttachments R t e) :=
  fun a go => action a S budget large (localBound a) go

end GI.Faithful.Ordinary.Frame.Quartic.FullAttachment

