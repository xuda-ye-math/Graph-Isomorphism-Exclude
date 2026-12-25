module

public import Isomorphism.LogSquared.LightRAM.RowReturn

@[expose] public section

/-! # Match the three stages with the recorded child answers and the two equalizers -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula First First.Image First.Quartic.Inflation
open First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed
open GI.Position.Equalizer EqualizerRAM GI.RAM.ShortRead Coupling
open GI.RAM.SingleExponential.Subset


abbrev Response (b : RowCut) := b.family.VectorReply b.x.N.x (Pairing.ψ b)

structure Service (b : RowCut) where
  f : ∀ q, Response b q
  middle : Stages.middle f = Pairing.solve b
  last : Stages.last f = b.x.N.ambientIntersection

namespace Win

variable (w : Win) (f : Service w.b)

abbrev sheet : Sheet where
  w := w
  result q := (Stages.first f.f (w.issue q)).answer

abbrev gather := w.b.E.gatherOver w.b.trimMap w.b.x.B.t w.b.listed w.gs
  w.b.source w.target rfl (w.b.family.commutes w.b.I (w.b.roll.atRow_mem w.b.i)) w.z.ψ

abbrev data := w.gather.run (Stages.first f.f)

theorem archive :
    (w.data f).data = w.taskList.map fun q => (q,(w.sheet f).result q) :=
  Query.gather_run _ _ _ _

abbrev middle (a : w.b.E.ArchiveOver w.b.trimMap w.b.x.B.t w.b.listed w.gs
    w.b.source w.target rfl (w.b.family.commutes w.b.I (w.b.roll.atRow_mem w.b.i)) w.z.ψ) :=
  w.b.E.finish w.b.trimMap w.b.x.B.t (Letters.d w.b) w.gs w.b.source w.target rfl
    (w.b.family.commutes w.b.I (w.b.roll.atRow_mem w.b.i)) w.z.ψ a
    w.r.projected w.top w.r.project_top

abbrev last := w.b.family.joinProduct w.b.x.N.x w.b.x.N.η w.b.x.N.R.recover w.z.ψ
  w.z.q w.m w.b.x.N.A.ambient.subtype_injective (w.b.x.N.A.complement_le _)

theorem middle_eq :
    (w.middle (w.data f)).run (Pairing.solve w.b) = (w.sheet f).solved := by
  unfold middle GI.Position.Batches.Context.Corrections.finish
  erw [w.archive f]
  rfl

theorem result : w.r.follow.run f.f = (w.sheet f).output := by
  rw [w.program]
  have base := Stages.chain_run f.f w.gather w.middle w.last
  have mid := (congrArg (w.middle (w.data f)).run f.middle).trans (w.middle_eq f)
  exact base.trans ((congrArg (fun cs => (w.last cs).run (Stages.last f.f)) mid).trans
    (congrArg (w.sheet f).combine.run f.last))

end Win

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
