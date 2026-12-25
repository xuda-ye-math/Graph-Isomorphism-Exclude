module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Dispatch.Table

@[expose] public section

/-!
# Execution of projected tables on the original tape

All questions here are paid by the actual lifted service. In particular its
validity lemma only needs answers for the path exercised by this service.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

namespace Endgame

open GI.RAM.First GI.RAM.First.Image
open GI.Quartic.Model.Reduced.Installed
open GI.Faithful.Ordinary.Frame.Enumeration.Model (plan width budgetGrants)
open GI.Quartic.Model.Installed (localPlan)
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal

variable {main : GI.CFSG.Factors} {α β : Type} {Γ : Context α}

open GI.Bound GI.Tables
variable {T : Schedule}

open GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic
open GI.Vector.Homogeneous.Relative
open GI.Position.Batches
open GI.FiniteAlgebra

open GI.Quartic.OrdinaryRAM.Regular

namespace Screen

variable {A : Settings T} {y : α → Case A}

open GI.Quartic.TableRAM.Lifted (Link)

namespace Grid

section One

variable {y : Case A} (z : Grid y)

theorem allowed (hz : z.Installed) (w : y.Ask) (used : z.link.reached w) :
    y.allowed w := by
  change w ∈ z.link.task.requests y.root.respond at used
  erw [hz] at used
  exact (z.service.priced y.root.respond).2.2 w used

theorem sound (hz : z.Installed) : z.link.sound :=
  fun w hw => y.root.correct w (z.allowed hz w hw)

theorem log_eq (hz : z.Installed) : z.link.log = z.log := by
  change y.root.log z.link.task = _
  erw [hz]
  rfl

theorem reply_eq (hz : z.Installed) : z.link.answer = z.reply := by
  change GI.RAM.ShortRead.Pullback.reply z.localData.action
    (z.link.task.run y.root.respond) = _
  erw [hz,z.numbered]
  rfl

end One

def Computes (A : Settings T) : Prop :=
  ∀ {α : Type} {Γ : Context α} {y : α → Case A}, Given Γ y →
    ∀ z : ∀ i, Grid (y i), Word Γ (fun i => (z i).packet) →
      Layers.Plays Γ (fun i => (z i).log) (fun i => (z i).reply)

variable {z : ∀ i, Grid (y i)}

theorem ports (h : Given Γ y) (hz : ∀ i, (z i).Installed) :
    Link.Ports Γ (fun i => (z i).link) := by
  intro β Δ e addr he w active word
  exact (h.pull e addr he).projected w
    (fun i => (z (e i)).allowed (hz (e i)) (w i) (active i)) word

theorem run (compute : TableRAM.Lifted.ComputesAt GI.Quartic.OrdinaryRAM.Timing.work) (h : Given Γ y)
    (hz : ∀ i, (z i).Installed) (packet : Word Γ (fun i => (z i).packet)) :
    Layers.Plays Γ (fun i => (z i).log) (fun i => (z i).reply) :=
  (Link.run (x := fun i => (z i).link) compute h.ambient.core.degree
    h.ambient.core.scale (packet.congr fun i => (z i).packet_eq)
    h.ambient.core.data.columns.gens (fun i => (z i).sound (hz i)) (ports h hz)).congr
    (fun i => (z i).log_eq (hz i)) (fun i => (z i).reply_eq (hz i))

theorem computes (main : GI.CFSG.Factors)
    (compute : TableRAM.Lifted.ComputesAt GI.Quartic.OrdinaryRAM.Timing.work) : Computes (Scene.setup (main := main)) := by
  intro α Γ y h z packet
  exact run compute h (fun i => (z i).installed) packet

end Grid

end Screen

end Endgame

end GI.Quartic.Large.Linear.Jobs.VectorRAM

