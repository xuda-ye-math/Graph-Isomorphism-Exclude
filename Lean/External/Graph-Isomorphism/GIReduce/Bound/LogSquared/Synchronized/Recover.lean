module

public import GIReduce.Bound.LogSquared.Synchronized.Project
public import GIReduce.Vector.Homogeneous.Quartic.Attachment.Return
public import GIReduce.Bound.LogSquared.Synchronized.Roster

@[expose] public section

/-!
# Restoring the projected coset and rejecting a failed projection
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry.FullAttachment
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open GI.Abelian.Preliminary Track Focused
variable {d e w u n l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    (a : FullAttachment R e)
open GI.LogSquared.Wide.Synchronized

variable (h : a.gate) (main : GI.CFSG) (hd : 5 ≤ d) (U : Early.Space R c l t n e)
    (T : TablesAt R c l t n work calls) (b fee : ℕ)
    {localWork localCount : ℕ}
    (budget : returnCost j e b + fee + fee ≤ localWork)
    (room : Selected.cost (Early.degree j e) fee work ≤ localWork)
    (one : 1 ≤ localCount)
    (count : Focused.Route.count (Early.degree j e) (Early.degree j e) calls ≤ localCount)
    (go : VectorEntry.At R e hd c l t (.inr a))

def compare (z : GeneratorCoset (a.parent.problem.visible a.system).range) :
    After go (a.projectedGood (some z)) (3*localWork) (3*localCount) := by
  let A := a.parent.problem
  let D := A.baseFactors a.system a.base a.parent.pair
  let B := A.roster a.system a.base a.relations h.2 a.parent.pair
  have hi : ∀ i j, Nonempty (A.fullFactors a.system a.base i ≃* A.fullFactors a.system a.base j) :=
    fun _ _ => ⟨MulEquiv.refl _⟩
  have hl : a.profile.label = (A.visibleState a.system a.base).label :=
    congrArg (fun x => x.label) a.visible_eq.symm
  exact Synchronized.run (gate := a.projectedGood (some z)) (A.baseView a.system a.base) B D
    (A.baseView_supported a.system a.base a.parent.pair)
    (A.roster_hidden a.system a.base a.relations h.2 a.parent.pair)
    (A.diagonal a.system a.base a.parent.pair) a.parent.frame.gens a.parent.frame.generated
    (A.diagonal_onto a.system a.base a.parent.pair) main hd U T b fee budget room one count
    (A.sync_class a.system a.base a.parent.pair) hi (A.projectNumbered a.system)
    a.admissible a.positive go a.visible_reached hl (a.mass_eq.le.trans a.parent.localMass) rfl
    (A.restored a.system a.base a.cells h.1 z)
    (fun hz => A.restored_exact a.system a.base a.cells h.1 z hz)
    (fun ans => (A.syncReply a.system a.base a.parent.pair a.relations h.2 a.cells h.1 z ans).data)
    (fun hz ans ha _ => A.syncReply_good a.system a.base a.parent.pair
      a.relations h.2 a.cells h.1 z hz ans ha)

def next (z : a.Projected) :
    After go (a.projectedGood z) (3*localWork) (3*localCount) :=
  match z with
  | none => After.stop go (none : a.parent.frame.Raw)
      (fun he _ => ⟨(show a.parent.pair.solutions = ∅ from he).symm,
        fun _ hv => by contradiction⟩)
  | some y => a.compare h main hd U T b fee budget room one count go y

end GI.LogSquared.Wide.VectorEntry.FullAttachment
end
