module

public import Isomorphism.LogSquared.RelativeRAM.Joint.Input

@[expose] public section

/-! # Cell and motion access through the joint action -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeJointPlay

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

open GI.LogSquared.Wide.Wire.RelativeFactorPlay
open GI.Quartic.TableRAM.Primitive (Parsed parse)
open GI.Quartic.TableRAM.Primitive

open GI.RAM.ShortRead

namespace Task
variable (z : Task)

abbrev project := z.labels.projection z.D
abbrev matrix := z.project.cells z.cells
abbrev motion := z.u.action.comap z.project.project

end Task

namespace Visible
variable {z : α → Task} (v : Visible Γ z)
include v

theorem cell (a b : ∀ i, Fin (z i).u.degree)
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val)) :
    Word Γ (fun i => Pullback.reply (z i).project.base.action ((z i).matrix (a i) (b i))) := by
  let _ : ∀ i, Group (z i).link.J := fun i => (z i).link.J.toGroup
  exact v.link.seen.pull (fun i => (z i).cells (a i) (b i)) (v.data.clipped a b ha hb)

theorem image (g : ∀ i, (z i).link.J)
    (hg : Scan.Table Γ (fun i => (z i).project.base.action (g i))) :
    Scan.Table Γ (fun i => (z i).motion.toPerm (g i)) := by
  let _ : ∀ i, Group (z i).link.J := fun i => (z i).link.J.toGroup
  have h := v.link.seen.project g hg
  have pair := TablesRun.action_on (fun i => (z i).D.base) (fun i => (z i).u.action)
    (fun i => [(z i).project.project (g i)]) v.data.size v.data.degree v.data.nested
    ((Num.const Γ 1).put.append (Word.append h (Word.const Γ [])))
  have right := First.Direct.Extension.right v.data.size v.data.degree pair
  exact right.get v.data.degree (i := fun _ => ⟨0,Nat.lt_succ_self 0⟩) (Num.const Γ 0)

theorem motion : Scan.Batch Γ (fun i => (z i).project.base.gens.map
    ((z i).project.base.action.prod (z i).motion.toPerm)) := by
  apply v.link.motion v.data.degree (fun i => (z i).motion)
  intro β Δ e inc g hg
  exact (v.pull inc).image g hg

end Visible

end GI.LogSquared.Wide.Wire.RelativeJointPlay
end
