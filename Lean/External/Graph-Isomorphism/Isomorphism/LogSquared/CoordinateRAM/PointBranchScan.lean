module

public import Isomorphism.LogSquared.CoordinateRAM.PointNavigation
public import Isomorphism.LogSquared.CoordinateRAM.PointLocalRead

@[expose] public section

/-! # Use the representative and transport recorded in the concrete branch -/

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


theorem isScanned (v : ChiefJob) (k : Index v) : (branch v k).Scanned := by
  let w := Fintype.ofFinite (Native.Whole v.D v.covers v.main (orbits v.D))
  with_reducible_and_instances
    exact @Branch.scanned (frame v k) w (generatorsAt v.D v.covers v.main (atRow v k) v.size)
      (PreSource.ready v.D v.covers v.main (slots v) (atRow v k))

variable {y : α → ChiefJob} (h : ChartData Γ y)
    (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))
variable (a : ∀ i, Block (y i) (r i))
    (ha : Spectral.At Γ (fun i => (y i).D.activeRows)
      (fun i => baseSlot (y i) (r i) (a i)))
variable (u : PermList Γ (fun i => cutRows (y i) (r i)))


abbrev drive (v : ChiefJob) (k : Index v) (x : Block v k) : Source v k := by
  with_reducible_and_instances exact (branch v k).D.transport x

abbrev travel (v : ChiefJob) (k : Index v) (x : Block v k) :=
  v.act (drive v k x).val.val

include h hr ha u in
theorem navigation :
    Spectral.At Γ (fun i => (y i).D.activeRows)
      (fun i => baseSlot (y i) (r i) ((branch (y i) (r i)).representative (a i))) ∧
    Scan.Table Γ (fun i => travel (y i) (r i) (a i)) := by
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
    have mk : ∀ i, Branch.Ordered (branch (y i) (r i)).D (s i) (addresses (y i) (r i)) :=
      fun i => by
        have hs := isScanned (y i) (r i)
        unfold Branch.Scanned at hs
        exact hs
    have q := Branch.navigate (π := fun i => moveAct (y i) (r i))
      (fun i => (branch (y i) (r i)).D) s mk t ord h.data.degree hn v
    refine ⟨l.slot _ q.1,?_⟩
    have ht := q.2
    dsimp only [travel,drive,restrictAct,MonoidHom.comp_apply,Row.incl,Subgroup.coe_subtype] at ht ⊢
    exact ht

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
