module

public import Isomorphism.LogSquared.FrameRAM.LocalAtomPair
public import GIReduce.LogSquared.Positions.TreeDualImageReady

@[expose] public section

/-! # The original section charges on the computed paired table -/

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
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open DualAxis
variable {a : α → Space} {U D : ∀ i, (a i).Flat}
  {x y : ∀ i, (a i).V} {ρ : ∀ i, (a i).Motion}
open GI.LogSquared.Wide.Wire GI.Service
variable {g h : ∀ i, (a i).G} {S : ∀ i, Subgroup (a i).G} {f : ∀ i, (a i).DualList}
open GI.Linear
namespace Decomposition
variable (d : Decomposition)
variable (j : d.I)

theorem small : (d.slice j).width ≤ d.r :=
  atom_width d.μ (Detect.cover d.k) d.chosen d.width j

abbrev tagBase := tagged (F := (d.slice j).F) (V := (d.slice j).V)
  (J := (d.slice j).act.range) (T := d.k.T j)
  (d.block j).q (d.block j).onto (d.block j).central (d.choice j).model
  (d.chosen.irreducible d.μ _ j) (d.k.large j) (d.small j)

def tag : Tagged (d.k.T j) (d.slice j).F (d.slice j).V d.p (d.k.width j) d.r where
  pair := (d.block j).D
  ψ := (d.block j).inherited.act
  central := (d.tagBase j).central
  kernel := (d.tagBase j).kernel
  irreducible := (d.tagBase j).irreducible
  cost := by
    let h₀ := (d.tagBase j).cost
    exact ⟨h₀.fits,h₀.natural,h₀.dimension,h₀.matrix,h₀.order,h₀.period,h₀.kernel⟩

def piece : Piece (d.k.T j) d.p d.r where
  F := (d.slice j).F
  V := (d.slice j).V
  characteristic := d.field
  n := d.k.width j
  tag := d.tag j
end Decomposition
end Local

end Node

end GI.LogSquared.FrameRAM
end
