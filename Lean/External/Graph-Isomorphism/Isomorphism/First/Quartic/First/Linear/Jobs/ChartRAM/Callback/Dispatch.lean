module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Callback.Packet

@[expose] public section

/-!
# A record for an ordinary dispatch at any cut

The guard influences correctness alone. The actual short computation
appends a pure recovery to the callback. The event is therefore still
the singleton event of the reentry itself.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful

open GI.Faithful.Ordinary GI.Quartic.OrdinaryRAM
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Engine

open GI.Tasks GI.Faithful.Ordinary.Frame

open GI.Abelian.Preliminary GI.RAM.ShortRead.Pullback

namespace Callback


namespace FrameJob

open GI.Height
universe w

variable (x : FrameJob) {e : ℕ} {j : Internal x.d} {R : Frame j} {t : Raised.Plan}
    {X : Tariff.Auxiliary.{w}} (A : AuxWire X)
    (P : (Mixed.family R e X).Program (fun z : R.Request t.rules => z.val.Reply))
    (f : R.ShortAnswers t.rules) (node : Mixed.Ticket R e ⊕ X.Job)
    (models : GI.CFSG.Factors) (est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (price : Mixed.Budget t e) {y : Mixed.State}
    (reach : Mixed.Reached R e y) (hl : (Mixed.family R e X).label node = y.label)
    {m : ℕ} (hm : x.F.taskMass ≤ m)
    (edge : Mixed.Edge x.d (Mixed.factor x.d e) y (Mixed.ordinary x.F))
    {guard gate : Prop} (full : guard → gate → listGroup x.N ≤ listGroup x.z.right.generators)

abbrev dispatch :=
  x.cut.dispatch x.B x.gen x.gamma x.z x.L x.geometry (P.recall node) models est price x.hd
    reach hl hm edge full

theorem physical (hsize : x.measure = j.measure)
    (good : ∀ z : R.Request t.rules, z.val.Good (f z)) :
    let p := x.dispatch P node models est price reach hl hm edge full
    ∃ l : Script, visible A P f node (p.visits f) (p.body.requests f) l ∧
      x.Answers l (p.body.run f) := by
  have he := x.cut.frame_exact x.B x.gen x.gamma x.z x.L x.geometry
  have hc := x.cut.job_compact x.B x.gen x.gamma x.z
  let p := Mixed.reentry (P.recall node) models est price x.hd reach hl x.F he hc edge
  obtain ⟨l,vis,desc⟩ := exchange A P f node models est price x.hd reach hl x.F he hc edge good
  change ∃ l : Script, visible A P f node (p.visits f)
    ((p.body.bind (fun a => .done (x.recover a))).requests f) l ∧
    x.Answers l ((p.body.bind (fun a => .done (x.recover a))).run f)
  rw [GI.Query.requests_bind,GI.Query.requests,List.append_nil,GI.Query.run_bind,GI.Query.run]
  refine ⟨l,vis,p.body.run f,?_,rfl⟩
  unfold input
  rw [hsize]
  exact desc

end FrameJob
end Callback
end GI.Quartic.Large.Linear.Jobs.ChartRAM


