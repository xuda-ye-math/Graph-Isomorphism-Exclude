module

public import Isomorphism.LogSquared.FrameRAM.SummandRead
public import GIReduce.LogSquared.Positions.TreePassiveSocle

@[expose] public section

/-! # Install the two socle passes on the preimage of the matrix socle -/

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
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.RadicalFree GI.Abelian.Heavy
namespace Layer

variable (v : Node) (hs : Group.IsSolvable v.passiveImage) (gap : v.StrictInput)
    (P : ∀ M : minima (MatrixImage.residual v), Power M)
    [Fintype (minima (MatrixImage.residual v))]
open GI.Service GI.Vector.Source GI.LogSquared.Positions
abbrev base := Passive.layer (MatrixImage.q v) P

theorem roots : listGroup (MatrixImage.rows v hs gap) = base v P := by
  rw [MatrixImage.generated,base,Passive.layer,Movement.Blocks.image]
  exact congrArg (fun K => K.comap (MatrixImage.q v)) (GI.Quartic.component_span P).symm

theorem included : listGroup (MatrixImage.generators v) ≤ base v P := by
  rw [(MatrixImage.computed v).node.generated]
  change MatrixImage.subgroup v ≤ _
  rw [← MatrixImage.ker]
  exact (MatrixImage.q v).ker_le_comap _

abbrev topList := fullList (base v P) (MatrixImage.rows v hs gap) (roots v hs gap P)
abbrev lowList := GI.Service.liftList (base v P) (MatrixImage.generators v) (included v P)

theorem lower : listGroup (lowList v P) = (Passive.axes (MatrixImage.q v) P).ker := by
  rw [lowList,liftList_eq,(MatrixImage.computed v).node.generated,axes_ker,MatrixImage.ker]

def plan (hs : Group.IsSolvable v.passiveImage) (gap : v.StrictInput)
    (P : ∀ M : minima (MatrixImage.residual v), Power M) : Plan where
  v := (MatrixImage.view v).restrict (base v P)
  I := Index P
  T := simpleType P
  π := Passive.axes (MatrixImage.q v) P
  onto := axes_onto _ (MatrixImage.onto v) P
  d := MatrixImage.parameter v
  bounded := GammaHat.of_injective _ (Upper.faithful P) (MatrixImage.bounded v)
  s := topList v hs gap P
  full := fullList_eq _ _ _
  t := lowList v P
  ker := lower v P

end Layer

end Summand

end Node

end GI.LogSquared.FrameRAM
end
