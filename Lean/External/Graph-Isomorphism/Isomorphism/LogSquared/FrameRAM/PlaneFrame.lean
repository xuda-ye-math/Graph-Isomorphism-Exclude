module

public import Isomorphism.LogSquared.FrameRAM.PlaneCoordinates
public import Isomorphism.LogSquared.FrameRAM.StackPack

@[expose] public section

/-! # Encode a displayed subspace by a full-rank column matrix -/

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
open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Positions GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.ShortRead
namespace Plane
variable {p : ℕ} [Fact p.Prime] {d : Plane p} (u : d.Flat) {r : ℕ} (hr : u.inside.width = r)

open GI.LogSquared.Positions

def Flat.chosen (hr : u.inside.width = r) : Basis (Fin r) d.F u.U :=
  u.inside.basis.reindex (finCongr hr)

def Flat.frame (hr : u.inside.width = r) : Stacks.Space d.F d.width r :=
  d.basis.equivFun.toLinearMap.comp (Stack.frame (u.chosen hr))

theorem Flat.column (j : Fin r) (l : Fin d.width) :
    Stacks.entry (u.frame hr) j l =
      d.basis.equivFun (u.embed (u.inside.basis ((finCongr hr).symm j))) l := by
  change d.basis.equivFun (((u.chosen hr).equivFun.symm (Pi.single j 1)).val) l = _
  rw [Basis.equivFun_symm_single]
  exact congrArg (fun x : u.inside.V => d.basis.equivFun (u.embed x) l)
    (Basis.reindex_apply u.inside.basis (finCongr hr) j)

theorem Flat.range : (u.frame hr).range = u.U.map d.basis.equivFun.toLinearMap := by
  rw [frame,LinearMap.range_comp,Stack.frame_range]

theorem Flat.independent : Function.Injective (u.frame hr) :=
  d.basis.equivFun.injective.comp (Stack.frame_injective (u.chosen hr))
end Plane

end Node

end GI.LogSquared.FrameRAM
end
