module

public import Isomorphism.LogSquared.ReplayRAM.AssemblyInline

@[expose] public section

/-! # The visible first cut and its exact answer -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

open GI.RAM.Formula GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful GI.Faithful.Ordinary GI.Bound
open GI.LogSquared.Wide
open GI.LogSquared.Wide.Wire (Family Projections Projector Responses WholeJob Site Phase)
namespace Assembly

variable {c : Rules} {w e : ℕ} (S : Assembly c w e)

def CutVisible : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (v : α → Visit) (h : ∀ i, S.source.Active (v i)),
    Num Γ (fun i => scale (v i).d) → Num Γ (fun i => (v i).d) →
    Word Γ (fun i => (v i).j.payload.encode) →
    Plays Γ (fun i => (S.mids (v i) (h i)).map (S.middle (v i)))
      (fun i => (v i).j.encodeReply ((S.cut (v i) (h i)).run (S.result (v i))))

theorem outcome (x : Visit) (h : S.source.Active x) :
    x.j.encodeReply ((S.cut x h).run (S.result x)) =
      x.j.encodeReply (S.f x.d x.hd x.j) := by
  rw [← S.finish x h,← S.source.output x h]
  unfold f Source.answers
  rw [Faithful.Driver.answer_eq]
  rfl

def envelope (x : Visit) := S.extent x + (x.size+2)^5

theorem max_answer (x : Visit) (h : S.source.Active x) :
    (x.j.encodeReply ((S.cut x h).run (S.result x))).length ≤ S.envelope x := by
  rw [S.outcome x h]
  exact (x.j.toInternal.reply_size _ (S.good x.d x.hd x.j)).trans (Nat.le_add_left _ _)

end Assembly

end GI.LogSquared.Replay
end
