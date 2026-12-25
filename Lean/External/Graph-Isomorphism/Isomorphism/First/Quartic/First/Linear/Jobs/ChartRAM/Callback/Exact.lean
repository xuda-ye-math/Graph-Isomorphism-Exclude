module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Callback.Records
public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Quartic.Reentry

@[expose] public section

/-!
# One recorded event for the actual mixed reentry

The event is either the raised terminal question or the exact
ticket named by the resume port. The recursive case contributes
one child even when that child's own list of questions is empty.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful

open GI.Faithful.Ordinary GI.Quartic.OrdinaryRAM
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Engine

open GI.Tasks GI.Faithful.Ordinary.Frame

namespace Callback

universe w

variable {d e : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {X : Tariff.Auxiliary.{w}} (A : AuxWire X)
    (P : (Mixed.family R e X).Program (fun z : R.Request t.rules => z.val.Reply))
    (f : R.ShortAnswers t.rules) (node : Mixed.Ticket R e ⊕ X.Job)

open GI.Height

variable (models : GI.CFSG.Factors) (est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (price : Mixed.Budget t e) (hd : 5 ≤ d)
    {y : Mixed.State} (reach : Mixed.Reached R e y)
    (hl : (Mixed.family R e X).label node = y.label)
    {v : Internal d} (F : Frame v) (he : F.Exact) (hc : v.Compact)
    (edge : Mixed.Edge d (Mixed.factor d e) y (Mixed.ordinary F))

theorem exchange (good : ∀ z : R.Request t.rules, z.val.Good (f z)) :
    let p := Mixed.reentry (P.recall node) models est price hd reach hl F he hc edge
    let a : Gate.Input := ⟨⟨d,hd,v⟩,F,j.measure⟩
    ∃ l : Script, visible A P f node (p.visits f) (p.body.requests f) l ∧
      Describes a l (v.encodeReply (p.body.run f)) := by
  let scope : R.Raised F t.domain t.depth :=
    Mixed.Reached.raised models est price (.extend reach edge) (.inr hc)
  let port := fun hn : ¬ F.Reached hd =>
    Mixed.resumePort node reach hl F he (F.unfinished_mass hd hn) hc edge
  let p := Raised.route (P.recall node) scope (t.grant j) F hd le_rfl
    (Mixed.ownTicket v t.a) port
  let a : Gate.Input := ⟨⟨d,hd,v⟩,F,j.measure⟩
  change ∃ l : Script, visible A P f node (p.visits f) (p.body.requests f) l ∧
    Describes a l (v.encodeReply (p.body.run f))
  unfold p Raised.route
  split
  · rename_i hn
    let q : R.Request t.rules := ⟨(F.question hd).pureTop,
      scope.allowed (t.grant j) F hd le_rfl (Mixed.ownTicket v t.a) hn⟩
    refine ⟨[external f q],Records.question (A.visible R e t.rules) P f node q,?_,?_⟩
    · exact fun _ => ⟨f q,good q,rfl,rfl⟩
    exact fun h => (h hn).elim
  rename_i hn
  let y := (port hn).child
  let z := P.recall node y
  change ∃ l : Script, visible A P f node [y] ((z.bind fun b => .done b).requests f) l ∧
    Describes a l (v.encodeReply ((z.bind fun b => .done b).run f))
  erw [GI.Query.run_bind,GI.Query.run,GI.Query.requests_bind,GI.Query.requests,List.append_nil]
  exact ⟨_,Records.child (A.visible R e t.rules) P f node y,
    (fun h => (hn h).elim),fun _ => rfl⟩

end Callback
end GI.Quartic.Large.Linear.Jobs.ChartRAM


