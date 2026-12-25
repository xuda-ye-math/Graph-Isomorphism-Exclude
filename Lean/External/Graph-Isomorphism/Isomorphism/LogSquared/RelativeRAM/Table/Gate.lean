module

public import Isomorphism.LogSquared.RelativeRAM.Table.Impose

@[expose] public section

/-! # An occupied intersection reaches exactly one limited packet -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

namespace Fiber

variable (x : Fiber)
abbrev Coset := GeneratorCoset x.H
abbrev room := x.h.ordinary.pull (x.D.embed.comp (MonoidHom.id x.H))
variable (a b : x.Coset)

abbrev ticket := x.room.single a b

def request : Limited x.X.F x.X.c x.X.w x.X.u :=
  ⟨x.ticket a b,fun hj =>
    (Nat.add_le_add_left (x.room.single_degree a b) _).trans (x.h.cap hj)⟩

abbrev back (z : (x.ticket a b).val.Reply) := x.room.recover x.D.base x.relations a b z

theorem actual :
    x.meet (some a) (some b) =
      .charge x.fee (.ask (x.request a b)
        (fun z => .done (x.back a b (Wide.Room.limitReply (x.ticket a b).val z)))) := by
  change Query.charge x.fee
    (Query.bind (Gate.issue x.h.cap (x.ticket a b))
      (fun z => Query.done (x.back a b (Wide.Room.limitReply (x.ticket a b).val z)))) = _
  rw [Gate.issue,dite_eq_left (x.room.single_degree a b)]
  rfl

theorem script :
    x.X.log (x.meet (some a) (some b)) = x.X.script (x.request a b) := by
  rw [x.actual]
  simp only [Sweep.Port.log,events,Query.requests,List.flatMap_singleton]

theorem result_eq (valid : ∀ q, Wide.valid q (x.X.f q)) :
    x.result (x.meet (some a) (some b)) =
      x.reply (x.back a b (x.X.f (x.request a b))) := by
  rw [x.actual]
  simp only [result,Sweep.Port.output,Query.run]
  exact congrArg (fun z => x.reply (x.back a b z))
    (Wide.Room.limitReply_eq _ _ (valid (x.request a b)))

end Fiber

end GI.LogSquared.Wide.Wire.RelativeRun
end
