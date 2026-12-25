module

public import Isomorphism.LogSquared.FrameRAM.LocalAtomSubspace
public import GIReduce.LogSquared.Positions.TreeDualDetectLink

@[expose] public section

/-! # All data of a single recognized semisimple action -/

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

structure Decomposition where
  space : Space
  forms : space.DualList
  p : ℕ
  r : ℕ
  [prime : Fact p.Prime]
  [field : CharP space.F p]
  faithful : Function.Injective space.act
  [semisimple : IsSemisimpleModule (Family.algebra space.act) space.V]
  fit : space.width ≤ r
  factors : Detect.Recognized space.G p r

attribute [instance] Decomposition.prime Decomposition.field Decomposition.semisimple

namespace Decomposition
variable (d : Decomposition)

abbrev k := d.space.chosen d.factors
abbrev I := d.k.I
abbrev sites := (d.space.positions d.k).after
abbrev E := d.k.E
abbrev action := d.space.act.comp d.E.subtype
abbrev active := d.space.activeAction d.E
abbrev quiet := (d.space.fixedAction d.E).actual

theorem direct : d.space.Splits d.E := by
  have := restrict_normal d.space.act d.E
  exact DualAxis.split _

abbrev movingForms := d.space.partForms d.forms d.direct.symm
abbrev fixedForms := d.space.partForms d.forms d.direct
abbrev index := d.active.index d.movingForms
abbrev μ := DualAxis.active d.action
abbrev chosen := Detect.chosen d.space.act d.k d.faithful d.fit d.index

theorem width : d.active.width ≤ d.r := by
  let _ : Module.Finite d.space.F d.space.V := Module.Finite.of_finite
  exact (Nat.mul_le_mul_right _ (DualAxis.moving d.action).finrank_le).trans d.fit

abbrev site := Detect.site d.space.act d.k d.faithful
end Decomposition
end Local

end Node

end GI.LogSquared.FrameRAM
end
