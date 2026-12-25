module

public import Isomorphism.LogSquared.CoordinateRAM.PointOrbit

@[expose] public section

/-! # Scan the ordered block orbits with the actual cut generators -/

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

namespace JobTape
open GI.RAM.First.Quartic.OrbitScan GI.Vector.Coordinates PositionTape

abbrev sourceGens (y : ChiefJob) (i : Index y) :=
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  (Native.original y.D y.covers y.main (atRow y i)).inside y.covers y.main (orbits y.D)
    (generatorsAt y.D y.covers y.main (atRow y i) y.size)
    (PreSource.ready y.D y.covers y.main (slots y) (atRow y i))

theorem imageGens (y : ChiefJob) (i : Index y) :
    (sourceGens y i).map (restrictAct y i) = cutRows y i := by
  unfold sourceGens Row.inside GI.FiniteAlgebra.Transport.asMembers
  rw [List.map_map]
  have eq := List.attach_map_val (l := rowGens y i) (f := rowAct y i)
  dsimp only [Function.comp_def,restrictAct,Row.incl,MonoidHom.comp_apply,
    Subgroup.coe_subtype,cutRows,rowGens,rowAct,restriction,family,Native.original,Native.row] at eq ⊢
  refine Eq.trans ?_ eq
  apply List.map_congr_left
  intro x _
  rfl

abbrev rep (y : ChiefJob) (i : Index y) :=
  SlotOrbit.first (moveAct y i) (sourceGens y i) (addresses y i)

abbrev route (y : ChiefJob) (i : Index y) :=
  SlotOrbit.route (moveAct y i) (sourceGens y i) (addresses y i)

variable {y : α → ChiefJob} (h : ChartData Γ y)
    (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))
variable (a : ∀ i, Block (y i) (r i))
    (ha : Spectral.At Γ (fun i => (y i).D.activeRows)
      (fun i => baseSlot (y i) (r i) (a i)))
variable (u : PermList Γ (fun i => cutRows (y i) (r i)))

include h hr ha u in
theorem scan :
    Spectral.At Γ (fun i => (y i).D.activeRows)
      (fun i => baseSlot (y i) (r i) (rep (y i) (r i) (a i))) ∧
    Scan.Table Γ (fun i => restrictAct (y i) (r i) (route (y i) (r i) (a i))) := by
  have t : Moves Γ (fun i => restrictAct (y i) (r i)) (fun i => moveAct (y i) (r i))
      (fun i => addresses (y i) (r i)) a := blockMoves h r hr a ha
  have l := (selection h r hr).blockList
  have ord : ∀ i, GI.Vector.Coordinates.Decompose.Effective.Listing (addresses (y i) (r i)) :=
    fun i => Blocks.order (frame (y i) (r i))
  let s := fun i => sourceGens (y i) (r i)
  have v : PermList Γ (fun i => (s i).map (restrictAct (y i) (r i))) := by
    have eq : (fun i => (s i).map (restrictAct (y i) (r i))) =
        (fun i => cutRows (y i) (r i)) := funext fun i => imageGens (y i) (r i)
    rw [eq]
    exact u
  have hn : Num Γ (fun i => (addresses (y i) (r i)).length) := l.length
  with_reducible_and_instances
    have m := anchor t ord h.data.degree hn s v
    have z := GI.RAM.First.Quartic.OrbitScan.transport t ord h.data.degree hn s v
    exact ⟨l.slot _ m,z⟩

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
