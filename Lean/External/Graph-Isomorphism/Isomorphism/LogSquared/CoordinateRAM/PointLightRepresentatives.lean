module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightKinds

@[expose] public section

/-! # Compare two unmarked positions by their scanned orbit representatives -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open RowPoints
open scoped _root_.Classical

namespace PositionTape


open GI.RAM.Quartic
open GI.Position.Equalizer
namespace Branch
variable {b : α → Branch}


def Tracks (Γ : Formula.Context α) (b : α → Branch) : Prop :=
  ∀ a : ∀ i, (b i).Block,
    Spectral.At Γ (fun i => (b i).z.slots) (fun i => (b i).origin (a i)) →
    Spectral.At Γ (fun i => (b i).z.slots)
      (fun i => (b i).origin ((b i).representative (a i)))

theorem same_block (t : Tracks Γ b) (x y : ∀ i, (b i).z.Row)
    (hx : Site Γ (fun i => (b i).z) x) (hy : Site Γ (fun i => (b i).z) y)
    (zx : ∀ i, (b i).z.tag (x i) = 0) (zy : ∀ i, (b i).z.tag (y i) = 0) :
    Num Γ (fun i => bit ((b i).board.A.color (x i) = (b i).board.A.color (y i))) := by
  obtain ⟨a,ha,sa⟩ := block_site (b := b) hx zx
  obtain ⟨d,hd,sd⟩ := block_site (b := b) hy zy
  have q (j : ∀ i, (b i).Block)
      (s : Spectral.At Γ (fun i => (b i).z.slots) (fun i => (b i).origin (j i))) :
      Site Γ (fun i => (b i).z) (fun i => Sum.inl ((b i).representative (j i))) :=
    ⟨t j s,Num.const _ 0⟩
  apply ((q a sa).sameSlot (q d sd)).congr
  intro i
  apply congrArg bit
  apply propext
  rw [ha i,hd i]
  exact ((b i).block_color (a i) (d i)).symm

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
