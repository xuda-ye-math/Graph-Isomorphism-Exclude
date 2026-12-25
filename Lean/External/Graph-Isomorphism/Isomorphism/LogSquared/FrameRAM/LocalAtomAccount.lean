module

public import Isomorphism.LogSquared.FrameRAM.LocalAtomTagged

@[expose] public section

/-! # Simultaneous cost of every selected irreducible summand -/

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

theorem total : d.quiet.width + ∑ j, (d.piece j).width ≤ d.space.width :=
  inherited_budget d.space.act d.E (Detect.cover d.k) (Function.Embedding.refl d.I)
    d.chosen

variable (main : CFSG) (hr : 0 < d.r)

def account : Account d.p d.r d.space.width d.site where
  perfect := inferInstanceAs (Group.IsPerfect d.k.E)
  fixedWidth := d.quiet.width
  piece := d.piece
  total := d.total
  passiveCost := (disjoint_cost d.space.act d.E main d.faithful d.k.onto d.k.central
    d.k.small d.k.large hr d.fit).2.2.2.2.2.1
  localCost := by
    obtain ⟨_,ht,_,_,_,_,hb⟩ := disjoint_cost d.space.act d.E main d.faithful d.k.onto
      d.k.central d.k.small d.k.large hr d.fit
    have hm : inheritedWidth d.space.F (moving d.action) ≤ inheritedWidth d.space.F d.space.V :=
      (Nat.le_add_left _ _).trans ht.le
    rw [changeRate,mul_assoc]
    exact hb.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm))

def fixed : PassiveFactor d.p d.r where
  G := d.quiet.G
  F := d.quiet.F
  characteristic := d.field
  V := d.quiet.V
  ρ := d.quiet.act
  faithful := (DualAxis.quiet d.space.act d.E).range.subtype_injective
  small := d.site.light
  fits := (Nat.le_add_right _ _).trans (d.total.trans d.fit)
  order := (d.account main hr).passiveCost
end Decomposition
end Local

end Node

end GI.LogSquared.FrameRAM
end
