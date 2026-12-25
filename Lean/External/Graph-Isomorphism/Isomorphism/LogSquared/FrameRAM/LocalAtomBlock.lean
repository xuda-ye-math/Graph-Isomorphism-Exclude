module

public import Isomorphism.LogSquared.FrameRAM.LocalAtomDecomposition

@[expose] public section

/-! # The two covers attached to a displayed constituent -/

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

abbrev atom := d.chosen.W j
abbrev slice := d.active.constituent (d.atom j)
abbrev sliceForms := d.active.partForms d.movingForms
  (d.active.splitAt d.index ((d.atom j).restrictScalars d.space.F))
abbrev choice := d.space.choice d.factors j

def block : Coupled where
  choice := d.choice j
  base := (d.slice j).actual
  forms := d.sliceForms j
  q := (Detect.link d.k d.μ d.chosen j).choose
  onto := (Detect.link d.k d.μ d.chosen j).choose_spec.1
  central := (Detect.link d.k d.μ d.chosen j).choose_spec.2.1

theorem projects (x : d.E) :
    (d.block j).q ((d.slice j).act.rangeRestrict x) = Detect.factor d.k j x :=
  (Detect.link d.k d.μ d.chosen j).choose_spec.2.2 x

theorem lift (x : (d.block j).base.G) :
    (d.block j).q x = Detect.factor d.k j ((d.slice j).squash.rep x) := by
  exact (congrArg (d.block j).q ((d.slice j).squash.right x)).symm.trans
    (d.projects j _)
end Decomposition
end Local

end Node

end GI.LogSquared.FrameRAM
end
