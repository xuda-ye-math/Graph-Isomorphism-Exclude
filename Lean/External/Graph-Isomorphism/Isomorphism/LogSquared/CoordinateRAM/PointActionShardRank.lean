module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionShardChart

@[expose] public section

/-! # Recover the signed section of a row selected by its original number -/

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


open GI.FiniteAlgebra GI.Vector.Affine PointBoard
open GI.FiniteAlgebra.ExtensionRows
open scoped TensorProduct
namespace JobTape

open GI.Vector.Coordinates RowPoints
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))
    (z : ∀ b, ShardAt (y b) (i b))
    (hz : Spectral.At Γ (fun b => (y b).D.activeRows) (fun b => (z b).val.val))
    (k : ∀ b, ShardRow (y b) (i b) (z b)) (hk : Num Γ (fun b => (k b).val))

set_option maxHeartbeats 650000 in
theorem shardProjection (v : ChiefJob) (j : Index v) (a : ShardAt v j)
    (m : ShardRow v j a) :
    let R := (frame v j).R
    let x := (letterRows R a).get (lightRank R v.covers v.main (orbits v.D) a m)
    Atoms.recover (R.sets a.val.val a.property) (List.finRange _)
      (Atoms.read _ (Native.Row.ambient (C := v.D) a.val.val a.property) x) =
      shardPerm v j a m := by
  intro R x
  have t : shardElement v j a m = projectLetter R a x :=
    by with_reducible_and_instances exact RowPoints.projection R v.covers v.main (orbits v.D) a m
  unfold shardPerm
  rw [t]
  rfl

include h hi hz hk in
theorem shardTable :
    Scan.Table Γ (k := fun b => Physical.count (y b).D (z b).val.val (z b).property)
      (fun b => shardPerm (y b) (i b) (z b) (k b)) := by
  let a := fun b => (z b).val.val
  have c := fun b => (z b).property
  have n := letterCount (layers h) a hz h.degree c
  let j := fun b => lightRank (rankedRow i b) (y b).covers (y b).main (orbits (y b).D) (z b) (k b)
  let l := fun b => letterRows (rankedRow i b) (z b)
  let f := fun b => fun t : Atoms.stabilizer ((rankedRow i b).sets (a b) (c b))
      (Native.Row.ambient (C := (y b).D) (a b) (c b)) => t.val
  have hu := Atom.Probe.get (l := l) (f := f) (lightRows h i hi z hz) n (i := j) hk
  have w := Support.recoverTable (fun b => (rankedRow i b).sets (a b) (c b)) n
    (seenLetters h a hz c i hi)
    (fun b => Native.Row.ambient (C := (y b).D) (a b) (c b)) (fun b => (l b).get (j b)) hu
  refine Word.congr w fun b => ?_
  exact congrArg (Codec.permutation _).put (shardProjection (y b) (i b) (z b) (k b))

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
