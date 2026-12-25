module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Flow.Source

@[expose] public section

/-!
# The visible posting of a chart body

A pure final map changes only the answer encoder. The visits and
all expanded requests remain unchanged. This separates the local
transcript from the mass index used in its accounting proof.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Tasks GI.Height GI.Quartic.Large.Linear.Engine
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Quartic.OrdinaryRAM

open GI.Quartic.OrdinaryRAM.Regular

variable {r : Tables.Rates} (T : ∀ d, 5 ≤ d → Tables.Reduction r d)

section

variable {d e : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} (hd : 5 ≤ d)
    {X : Tariff.Auxiliary.{1}} (A : AuxWire X)
    (P : (Mixed.family R e X).Program (fun z : R.Request t.rules => z.val.Reply))
    (f : R.ShortAnswers t.rules) (node : Mixed.Ticket R e ⊕ X.Job)
    {α β : Type} (v : Bits) (encode : α → Bits)
    (q : R.ShortProgram t.rules α) (visits : List ((Mixed.family R e X).Child node))

def Posted : Prop :=
  ∃ l : Script, Callback.visible A P f node visits (q.requests f) l ∧
    Supports T ⟨d,hd,v,encode (q.run f),l⟩

variable {T hd A P f node v encode q visits}

theorem Posted.finish (b : β → Bits) (k : α → β)
    (h : Posted T hd A P f node v (fun x => b (k x)) q visits) :
    Posted T hd A P f node v b (q.bind (fun x => .done (k x))) visits := by
  unfold Posted
  erw [GI.Query.requests_bind,GI.Query.requests,List.append_nil,GI.Query.run_bind,GI.Query.run]
  exact h

end

theorem Site.posted (y : Site) (ok : y.Uses T) :
    Posted T y.a.hd y.A y.P y.a.f y.node y.x.X.word
      (fun a => chartReply y.x.C (y.x.C.packed a))
      y.handlers.body (y.handlers.visits y.a.f) := by
  obtain ⟨s⟩ := y.scheduled
  refine ⟨s.script,s.visible,y,s,ok,?_⟩
  rw [y.run]
  exact congrArg (fun b => Source.mk y.x.d y.a.hd y.x.X.word b s.script)
    (y.x.reply_eq (y.x.C.packed (y.raw y.transcript)))

end GI.Quartic.Large.Linear.Jobs.ChartRAM
