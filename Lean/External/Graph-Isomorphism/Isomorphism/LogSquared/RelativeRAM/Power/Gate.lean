module

public import Isomorphism.LogSquared.RelativeRAM.Power.Pair

@[expose] public section

/-! # When a restricted comparison makes a physical call -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativePowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.RelativeFactorPlay
namespace Visit
variable (v : Visit)

theorem failure (e : v.choices = []) : v.program = .done none := by
  unfold program step Wide.Room.step
  split
  · rfl
  · rename_i z l h
    exact (List.cons_ne_nil _ _ (h.symm.trans e)).elim

variable (z : v.b.Match) (l : List v.b.Match) (e : v.choices = z :: l)

theorem member (e : v.choices = z :: l) : z ∈ v.choices := by
  rw [e]
  exact List.mem_cons_self

theorem actual : v.program =
    .ask (v.cross z (v.member z l e)).call fun y =>
    .done (Star.decode v.x.D.base v.p v.a
      (v.x.data.receive (Star.left z v.tops) v.right (v.p.positive v.a)
        (v.fits.trans v.x.room.limit) v.x.D.base v.x.relations
        (Wide.Room.limitReply (v.cross z (v.member z l e)).ticket.val y))) := by
  unfold program step Wide.Room.step
  split
  · rename_i h
    exact (List.cons_ne_nil _ _ (e.symm.trans h)).elim
  · rename_i g r h
    obtain ⟨rfl,rfl⟩ := List.cons.inj (h.symm.trans e)
    let w := v.cross g (v.member g r e)
    change Query.bind (Gate.issue v.x.h.cap w.ticket) _ = _
    rw [Gate.issue,dite_eq_left w.grade]
    rfl

theorem trace : v.x.X.log v.program = v.x.X.script (v.cross z (v.member z l e)).call := by
  rw [v.actual z l e]
  simp only [Sweep.Port.log,events,Query.requests,List.flatMap_singleton]

theorem output (ok : ∀ q, Wide.valid q (v.x.X.f q)) :
    v.x.X.output v.program = (v.cross z (v.member z l e)).result := by
  rw [v.actual z l e]
  simp only [Sweep.Port.output,Query.run]
  rw [Wide.Room.limitReply_eq _ _ (ok (v.cross z (v.member z l e)).call)]
  rfl

end Visit

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
