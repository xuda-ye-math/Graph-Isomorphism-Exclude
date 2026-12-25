module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Enumeration.Table.Computes
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Estimate

@[expose] public section

/-!
# Exact replay of a live instance as input to the shared compiler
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


open Layers GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Enumeration

namespace Origin

variable (z : Origin)

abbrev value := Jobs.vectorReply z.N z.outcome.value
def sample := Cost.source z.a z.input z.value z.log

theorem actual_log (hw : z.Channels) :
    (z.delivery hw).trace z.program = z.log :=
  z.actual_path.symm

theorem actual_answer (hw : z.Channels) :
    z.answer (z.delivery hw) = z.value :=
  congrArg (Jobs.vectorReply z.N) z.observations.1.symm

theorem paid {layer : Routine} {N : ℕ} {t₀ : Raised.Plan}
    (res : Cost.Resources z.a layer N) (bill : Cost.Charge z.a t₀ layer N)
    (hw : z.Channels) :
    z.sample.wideSize + layer.fee N ≤ Cost.price t₀ layer N :=
  Cost.pay_to res bill z.input z.value z.log (res.input z.live z.branch)
    z.log_length (z.reply_length res hw)

theorem certified (hw : z.Channels) (hf : z.ShortValid) :
    z.MarkedCorrect (z.delivery hw) := z.correct hf

end Origin

structure Session {ρ : Tables.Rates} (T : ∀ d, 5 ≤ d → Tables.Reduction ρ d) where
  origin : Origin
  channels : origin.Channels
  valid : origin.ShortValid
  rate : origin.a.t.rates = ρ
  actual : HEq origin.a.S.tables (T origin.a.d origin.a.hd)

namespace Session

variable {ρ : Tables.Rates} {T : ∀ d, 5 ≤ d → Tables.Reduction ρ d}

abbrev sample (u : Session T) := u.origin.sample

set_option maxHeartbeats 500000 in
theorem plays (good : TableRAM.EnumerationComputes T Timing.work) : Cost.PlaysOn (@sample _ _ ρ T) := by
  intro α Γ v hd _ hw input
  dsimp only [sample,Origin.sample,Cost.source] at hd hw input ⊢
  let z := fun i => (v i).origin
  let d := fun i => (z i).delivery (v i).channels
  have initial : Seen Γ z := Seen.read input
  have exactRun := initial.playStamped d good (fun i => (v i).rate)
    (fun i => (v i).actual) hd hw (fun i => (v i).valid)
    (fun i => (z i).certified (v i).channels (v i).valid)
  exact exactRun.congr (fun i => (z i).actual_log (v i).channels)
    (fun i => (z i).actual_answer (v i).channels)

end Session

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
