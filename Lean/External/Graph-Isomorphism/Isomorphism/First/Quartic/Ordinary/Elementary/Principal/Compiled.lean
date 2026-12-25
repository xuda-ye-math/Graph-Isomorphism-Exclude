module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Enumeration.Table.Computes
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Sessions

@[expose] public section

/-!
# One compiled principal routine for the whole table family
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype


open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Enumeration

open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

namespace Session

variable {ρ : Tables.Rates} {T : ∀ d, 5 ≤ d → Tables.Reduction ρ d}

def Required (z : Origin) (m : ℕ) (c : Controller) (N : ℕ) (r : Routine) :=
  Executes z.a z.a.visible m c N r z.input (Jobs.vectorReply z.N) z.outcome

def Scheduled (z : Origin) (m : ℕ) (layer : Routine) (N : ℕ) (r : Routine) :=
  ∀ w : Bits, w.length ≤ layer.fee N → ∃ n,
    Eval (schedule m z.a.d (z.a.visible.ask z.a.node)
      (z.a.visible.reply z.a.P z.a.f z.a.node)) r.code (held z.input w) (held z.value w)
        z.issued n ∧ n ≤ r.fee N

theorem required (z : Origin) (m : ℕ) (c : Controller) (N : ℕ) (r : Routine)
    (run : Scheduled z m c.layers N r) : Required z m c N r :=
  ⟨z.issued,z.children,z.queries,run⟩

theorem fitted (u : Session T) :
    u.origin.issued.map (fun q => (u.origin.a.visible.ask u.origin.a.node q,
      u.origin.a.visible.reply u.origin.a.P u.origin.a.f u.origin.a.node q)) =
      (sample u).log := by
  dsimp only [sample,Origin.sample,Cost.source,Origin.log]
  exact congrArg (fun f => u.origin.issued.map f)
    (show (fun q => (u.origin.a.visible.ask u.origin.a.node q,
      u.origin.a.visible.reply u.origin.a.P u.origin.a.f u.origin.a.node q)) =
        u.origin.message from rfl)

theorem complete (t₀ : Raised.Plan) (good : TableRAM.EnumerationComputes T Timing.work)
    (layer : Routine) (m : ℕ) :
    ∃ r : Routine, ∀ (u : Session T) (N : ℕ),
      Cost.Resources u.origin.a layer N →
      Cost.Charge u.origin.a t₀ layer N → Scheduled u.origin m layer N r := by
  obtain ⟨r,run⟩ := @Cost.PlaysOn.compile.{2,1} _ _ (Session T) (@sample _ _ ρ T) (plays good) m t₀ layer
  refine ⟨r,?_⟩
  intro u N res bill
  have exec := @run u u.origin.Event u.origin.issued (u.origin.a.visible.ask u.origin.a.node)
    (u.origin.a.visible.reply u.origin.a.P u.origin.a.f u.origin.a.node)
    (fitted u) N (Nat.le_trans (by decide : 1 ≤ 2) res.cap.two) (u.origin.paid res bill u.channels)
  dsimp only [sample,Origin.sample,Cost.source] at exec
  exact exec

end Session

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
