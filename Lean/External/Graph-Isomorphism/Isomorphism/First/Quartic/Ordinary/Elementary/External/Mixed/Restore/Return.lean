module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Restore.Gather
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Process.Return

@[expose] public section

/-!
# Replaying the full restoration plan

The input coset may be arbitrary. In particular the same formula
works on the harmless default used after an unsuccessful relaxation.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.RestoreRAM

open Formula Image GI.Faithful GI.RAM.ShortRead GI.RAM.Quartic
open GI.FiniteAlgebra (Coordinates)
open GI.FiniteAlgebra.Transport Module
open GI.Position GI.Position.Batches GI.Position.Equalizer
open EqualizerRAM Elimination

namespace Patch

variable (t : Patch)

theorem plan : t.x.a.restore t.z = finish t.p t.z.rep t.short := by
  unfold Local.Task.restore GI.Position.Batches.Mixed.Node.restorePlan Family.recover
  rw [Selection.plan_run]
  rfl

end Patch

variable {α β : Type} {Γ : Formula.Context α} {t : α → Patch}
theorem Data.restored (h : Data Γ t) (ops : LinearRAM.Serves) :
    Word Γ (fun i => Pullback.reply (t i).x.act ((t i).x.a.restore (t i).z)) := by
  apply (finalTail (fun i => (t i).x.act) (fun i => (t i).p)
    (fun i => (t i).z.rep) (fun i => (t i).short) h.degree h.rep (h.short ops)).congr
  intro i
  exact congrArg (Pullback.reply (t i).x.act) (t i).plan.symm

theorem restore (ops : LinearRAM.Serves) {x : α → Prime.Job} (h : Prime.Visible Γ x) :
    Local.Restore Γ (fun i => (x i).a) := by
  intro z hz
  exact Data.restored (t := fun i => ⟨x i,z i⟩) ⟨h,hz⟩ ops

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.RestoreRAM

