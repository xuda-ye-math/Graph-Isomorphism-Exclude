module

public import Isomorphism.LogSquared.VectorRAM.Read
public import GIReduce.Bound.LogSquared.CoreSearch.Install

@[expose] public section

/-! # Terminal vector replies contain only charged external calls -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Payload.Motion
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Bound GI.Tasks GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM.Regular.Layers GI.LogSquared.Feedback
open GI.Quartic.Large.Linear
open GI.LogSquared.Wide.Focused Track VectorEntry.Carrier
open scoped IsMulCommutative GI.Faithful.Layer.Slice
variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
variable {e : ℕ}
set_option maxRecDepth 3200
set_option maxHeartbeats 850000


open VectorEntry
open Jobs.VectorRAM
open GI.LogSquared.CoreRAM (Packet)

open Jobs (vectorReply)
variable {h : Host e} {E : Test e} {z : h.extra.Job} (c : WideSplit.Slot h z)
    {work calls : ℕ}
    (stop : TerminalService h.x.F e h.c h.w h.u work calls)

abbrev leafAnswer (x : Leaf h) :=
  stop x.v.frame x.v.problem x.core.1 x.core.2 x.v.bounded x.v.sourced x.v.roots x.v.reached x.v.pair

def Installed (E : Test e) : Prop :=
  ∀ x : Leaf h, E h x.v x.core (h.port.log (leafAnswer stop x).body)
    (vectorReply x.v.frame ((leafAnswer stop x).body.run h.f))

theorem terminal (ready : Installed stop E)
    (s : Core.Result (pairQuery c.job)) (hs : c.job.problem.findCore = .inl s) :
    h.Writes (rule E h) z
      ((stop c.job.frame c.job.problem s.1 s.2 c.job.bounded c.job.sourced c.job.roots
        c.job.reached c.job.pair).action (.inr z) (h.P.recall (.inr z)) c.finish c.sound) := by
  let x : Leaf h := ⟨c.job,c.ordered,s,hs⟩
  let D := leafAnswer stop x
  let g : c.job.frame.Raw → h.port.Program (h.extra.Reply z) := fun y => .done (c.finish y)
  refine ⟨h.port.log (D.body.bind g),Local.Capture.external _,_,c.input,?_⟩
  change Route E h x.q _ ((atJob z).output ((D.body.bind g).run h.f))
  erw [Sweep.Port.log_bind,Query.run_bind,Query.run,c.output]
  change Route E h x.q (h.port.log D.body ++ []) (vectorReply _ (D.body.run h.f))
  rw [List.append_nil]
  exact Route.stop x (ready x)

end GI.LogSquared.Wide.Wire.Payload.Motion
end
