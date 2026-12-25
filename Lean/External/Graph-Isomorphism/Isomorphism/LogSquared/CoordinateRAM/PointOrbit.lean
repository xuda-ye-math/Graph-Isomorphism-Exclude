module

public import Isomorphism.LogSquared.CoordinateRAM.PointBlocks
public import Isomorphism.LogSquared.CoordinateRAM.PointLink

@[expose] public section

/-! # Use the active slot action to implement the restricted block motion -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models

namespace RowPoints
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief} [Nontrivial N.V] [DecidableEq P]
    (R : Row C) (c : CoverFacts) (main : GI.CFSG) (O : SlotOrbit C.activePerm)

open scoped _root_.Classical

theorem slotAct (a : R.Blocks c main O) (g : R.here c main O) :
    R.underlying c main O ((RightAction.ofPerm (R.blockPerm c main O)).act a g) =
      (RightAction.ofPerm C.activePerm).act (R.underlying c main O a) g.val.val := by
  rw [RightAction.ofPerm_act,RightAction.ofPerm_act,← map_inv,← map_inv]
  exact R.underlying_perm c main O g⁻¹ a

end RowPoints

namespace JobTape
open GI.RAM.First.Quartic.OrbitScan GI.Vector.Coordinates PositionTape

abbrev restrictAct (y : ChiefJob) (i : Index y) :=
  y.act.comp ((Native.original y.D y.covers y.main (atRow y i)).incl y.covers y.main (orbits y.D))

abbrev moveAct (y : ChiefJob) (i : Index y) :=
  Native.positionsAt y.D y.covers y.main (atRow y i)

abbrev addresses (y : ChiefJob) (i : Index y) :=
  (Native.original y.D y.covers y.main (atRow y i)).blockList y.covers y.main (orbits y.D)

abbrev baseSlot (y : ChiefJob) (i : Index y) :=
  Native.sourceSlot y.D y.covers y.main (atRow y i)

abbrev Block (y : ChiefJob) (i : Index y) :=
  Native.positions y.D y.covers y.main (atRow y i)

abbrev Source (y : ChiefJob) (i : Index y) :=
  Native.inside y.D y.covers y.main (atRow y i)

variable {y : α → ChiefJob} (h : ChartData Γ y)
    (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))
variable (a : ∀ i, Block (y i) (r i))
    (ha : Spectral.At Γ (fun i => (y i).D.activeRows)
      (fun i => baseSlot (y i) (r i) (a i)))

include h hr ha in
theorem blockMoves :
    Moves Γ (fun i => restrictAct (y i) (r i)) (fun i => moveAct (y i) (r i))
      (fun i => addresses (y i) (r i)) a := by
  intro β Δ e inc g hg
  have t := (layers h).activeMoves (fun i => baseSlot (y i) (r i) (a i)) ha
    e inc (fun i => (g i).val.val) hg
  have b := (selection h r hr).blockList.pull inc
  apply b.locate
  obtain ⟨j,hj,ej⟩ := t
  refine ⟨j,hj,fun i => (ej i).trans ?_⟩
  with_reducible_and_instances
    exact (RowPoints.slotAct (rankedRow r (e i)) (y (e i)).covers (y (e i)).main
      (orbits (y (e i)).D) (a (e i)) (g i)).symm

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
