module

public import Isomorphism.LogSquared.FrameRAM.PassiveRound

@[expose] public section

/-! # Every surviving change supplies a solvable projection and the final active enumeration bound -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.LogSquared.Positions GI.LogSquared.Models
variable {s w : Profile} {t W j : ℕ} {v : Node}

abbrev SwitchAt (v : Node) (t a : ℕ) := Change v.v a (t^14)

variable {a : ℕ} (d : SwitchAt v t a) (i : d.step.Job)

def landed (act : (d.step.next i).child.q.H →* Perm j) (inj : Function.Injective act) : Node :=
  ⟨v.p,(d.step.next i).points,(d.step.next i).limits,(d.step.next i).child,
    (d.step.next i).bases,j,act,inj⟩

theorem Round.change (q : Round t W j v.profile) (h : v.StrictInput)
    (main : CFSG) (c : CoverFacts) (f : PolarFacts) :
    ∃ b, Nonempty (SwitchAt v t b) := by
  let _ : Group.IsSolvable v.passiveImage := q.solvable
  exact ⟨_,⟨panelChange v.v main c f q.state.some (q.absolute h) v.B⟩⟩

variable {n : ℕ} (act : (d.step.next i).child.q.H →* Perm n) (inj : Function.Injective act)

theorem Round.next (q : Round t W j v.profile) (h : v.StrictInput)
    (main : CFSG) (hp : 0 < (d.step.next i).child.d) :
    Round t W (j+1) (landed d i act inj).profile :=
  ⟨(d.step.next i).solvable,⟨(d.step.next i).code hp⟩,
    (d.step.next i).change.advance v.v (d.step.next i).child.P main (q.absolute h)
      q.score ((d.step.next i).threshold.trans q.score.1)⟩

theorem Round.last (q : Round t W j v.profile) (h : v.StrictInput)
    (main : CFSG) (hj : j+1 = 8) :
    (landed d i act inj).profile.amount ≤ finalRate*W := by
  have ht : 0 < t := q.score.1 ▸ q.state.some.window.threshold
  exact (d.step.next i).change.finalSize v.v (d.step.next i).child.P main (q.absolute h)
    q.score ht hj

end Node

end GI.LogSquared.FrameRAM
end
