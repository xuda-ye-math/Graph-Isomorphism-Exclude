module

public import Isomorphism.LogSquared.LightRAM.RepairGather
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Process.Return

@[expose] public section

/-!
# Replaying the full restoration plan

The input coset may be arbitrary. In particular the same formula
works on the harmless default used after an unsuccessful relaxation.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM.Repair

open Formula Image GI.Faithful GI.RAM.ShortRead GI.RAM.Quartic
open GI.FiniteAlgebra (Coordinates)
open GI.FiniteAlgebra.Transport Module
open GI.Position GI.Position.Batches GI.Position.Equalizer
open EqualizerRAM Elimination

namespace Patch

variable (t : Patch)

theorem plan : t.x.restore t.z = finish t.p t.z.rep t.short := by
  unfold Job.restore GI.Position.Batches.Mixed.Node.restorePlan Family.recover
  rw [Selection.plan_run]
  rfl

end Patch

variable {aux : GI.RAM.Auxiliary.SingleExponential.Solver} {α β : Type} {Γ : Formula.Context α} {t : α → Patch}
theorem Data.restored (h : Data aux Γ t) (ops : Requests aux) :
    Word Γ (fun i => Pullback.reply (t i).x.act ((t i).x.restore (t i).z)) := by
  apply (RestoreRAM.finalTail (fun i => (t i).x.act) (fun i => (t i).p)
    (fun i => (t i).z.rep) (fun i => (t i).short) h.degree h.rep (h.short ops)).congr
  intro i
  exact congrArg (Pullback.reply (t i).x.act) (t i).plan.symm

theorem restore (ops : Requests aux) : Restores aux := by
  intro α Γ x h z hz
  exact Data.restored (aux := aux) (t := fun i => ⟨x i,z i⟩) ⟨h,hz⟩ ops

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM.Repair
