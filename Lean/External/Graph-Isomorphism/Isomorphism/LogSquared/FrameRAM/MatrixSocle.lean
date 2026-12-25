module

public import Isomorphism.LogSquared.FrameRAM.MatrixAlgorithm
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Core.Visible.OnDemand

@[expose] public section

/-! # The actual radical-free quotient and the preimage of its whole socle -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.LogSquared.Positions GI.RAM.ShortRead
namespace MatrixImage
open GI.LogSquared.CoreRAM GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
variable (v : Node) (hs : Group.IsSolvable v.passiveImage) (gap : v.StrictInput)

abbrev residual := v.H ⧸ subgroup v
abbrev q := QuotientGroup.mk' (subgroup v)
theorem onto : Function.Surjective (q v) := QuotientGroup.mk'_surjective _
theorem ker : (q v).ker = subgroup v := QuotientGroup.ker_mk' _

theorem below : (quotient v).ker ≤ (q v).ker := by
  rw [ker]
  exact (computed v).hidden

theorem bounded : GammaHat (parameter v) (residual v) := by
  let u := quotient v
  have h := (projection v).rangeRestrict_surjective
  let s : {t : v.H →* residual v // u.ker ≤ t.ker} := ⟨q v,below v⟩
  apply GammaHat.of_surjective (u.liftOfSurjective h s) _ (gamma v)
  intro y
  obtain ⟨x,rfl⟩ := onto v y
  exact ⟨u x,u.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv h) s x⟩

def problem (hs : Group.IsSolvable v.passiveImage) (gap : v.StrictInput) : Socle.Problem where
  v := view v
  L := residual v
  π := q v
  onto := onto v
  d := parameter v
  bounded := bounded v
  s := v.seeds
  full := v.seed_top
  t := generators v
  ker := (computed v).node.generated.trans (ker v).symm
  free := free v hs gap

def rows (hs : Group.IsSolvable v.passiveImage) (gap : v.StrictInput) : List v.H :=
  Socle.Input.rows (problem v hs gap)

theorem generated :
    listGroup (rows v hs gap) = (GI.Quartic.socle (residual v)).comap (q v) :=
  let p := problem v hs gap
  preRows_eq p.v.D p.π p.onto p.s p.full p.t p.ker p.free p.bounded

end MatrixImage

end Node

end GI.LogSquared.FrameRAM
end
