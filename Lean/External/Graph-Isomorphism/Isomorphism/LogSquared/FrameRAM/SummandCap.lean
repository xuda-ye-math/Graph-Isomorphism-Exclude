module

public import Isomorphism.LogSquared.FrameRAM.SummandPrepare
public import Isomorphism.LogSquared.FrameRAM.SummandAccess
public import GIReduce.LogSquared.Positions.TreePassiveRoundOrder

@[expose] public section

/-! # Every regular table fits the same budget as the radical computation -/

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
omit [Fintype (minima (MatrixImage.residual v))] in
include hs gap in
theorem cap (j : Index P) : Nat.card (simpleType P j) ≤ 2^(v.z.r^2) := by
  let _ := Finite.of_injective _ v.faithful
  let _ : ∀ i, Finite (v.axes.E i) := v.v.P.fields
  let _ : Group.IsSolvable v.passiveMap.range := hs
  let _ : Group.IsSolvable (MatrixImage.q v).ker := by
    rw [MatrixImage.ker]
    exact MatrixImage.radical v hs gap
  exact Passive.simple_order (MatrixImage.q v) (MatrixImage.onto v) P v.axes v.z.t
    (Passive.absolute v.axes v.z.t v.passiveMap gap) v.v.P.width
    (MatrixImage.free v hs gap) j

end Layer

end Summand

end Node

end GI.LogSquared.FrameRAM
end
