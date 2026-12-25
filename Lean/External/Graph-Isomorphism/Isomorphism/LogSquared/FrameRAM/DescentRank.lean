module

public import Isomorphism.LogSquared.FrameRAM.AnchorPull
public import Isomorphism.LogSquared.FrameRAM.PivotSize
public import Isomorphism.LogSquared.FrameRAM.Profile
public import Isomorphism.LogSquared.FrameRAM.DescentPassive

@[expose] public section

/-! # Every stack and difference call loses at least one full unit of panel rank -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
open GI.LogSquared.Positions GI.Service
namespace Sheet


def Heavy (b : Sheet) := b.node.z.M ≤ 2 * ∑ i ∈ b.B, b.node.v.P.u i

theorem Descent.decreases {b : Sheet} {x : b.Mark} (c : Descent x) (p : b.node.Model)
    (h : b.Heavy) : (c.child p).v.P.rank < b.node.v.P.rank := by
  change (b.node.v.P.without b.B).rank < b.node.v.P.rank
  exact lt_of_eq_of_lt (rest_depth b.B b.node.v.P.u b.node.z.M)
    (FrameTree.drop _ _ _ b.node.z.pos (Finset.subset_univ _) h)

theorem Descent.deletes {b : Sheet} {x : b.Mark} (c : Descent x) (p : b.node.Model) :
    b.node.profile.Deletes (c.child p).profile := by
  refine ⟨b.B,(c.child p).passiveImage,?_,rfl⟩
  change (perm (c.child p).v.q.incl).toPerm.range ≤ (perm b.node.v.q.incl).toPerm.range
  rw [perm,perm,RightAction.toPerm_ofPerm,RightAction.toPerm_ofPerm]
  rintro _ ⟨g,rfl⟩
  exact c.from_parent g

def Earlier (Γ : Formula.Context α) (b : α → Sheet) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ a : β → Node,
      (∀ i, (b (e i)).node.profile.Deletes (a i).profile) →
      (∀ i, (a i).v.P.rank < (b (e i)).node.v.P.rank) →
      Equipped Δ a → Solved Δ a

variable {b : α → Sheet}

theorem Earlier.pull (h : Earlier Γ b) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Earlier Δ (b ∘ e) := by
  intro γ Ω f j
  exact h (e := e ∘ f) ⟨j.port ∘ inc.port,fun k z =>
    (j.value (inc.port k) z).trans (inc.value k (f z))⟩

theorem Earlier.down (h : Earlier Γ b) (heavy : ∀ i, (b i).Heavy)
    (x : ∀ i, (b i).Mark) (p : ∀ i, (b i).node.Model) :
    Anchor.Down Γ x p := by
  intro β Δ e inc a ha
  apply h inc a
  · intro i
    obtain ⟨c,t⟩ := ha i
    rw [t]
    exact c.deletes (p (e i))
  · intro i
    obtain ⟨c,t⟩ := ha i
    exact lt_of_eq_of_lt (congrArg (fun v : Node => v.v.P.rank) t)
      (c.decreases (p (e i)) (heavy _))

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
