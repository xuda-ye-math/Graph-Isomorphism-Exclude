module

public import Isomorphism.LogSquared.FrameRAM.LocalAtomVisible

@[expose] public section

/-! # Reading the selected irreducible summand and its faithful image -/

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
variable {z : α → Decomposition} {W : α → ℕ}
namespace Visible
variable (v : Visible Γ z W)
include v
variable {j : ∀ i, (z i).I} (hj : Num Γ (fun i => Roster.rank (z i).sites (j i)))
include hj

theorem part : Member Γ (a := fun i => (z i).active)
    (fun i => (Detect.cover (z i).k (j i)).L) := by
  constructor
  intro β Δ e inc
  exact (v.initial.liftAt (k := fun i => (z i).k) v.fund.radius hj).test inc

theorem atom : Known Γ (a := fun i => (z i).active)
    (fun i => ((z i).atom (j i)).restrictScalars (z i).space.F) :=
  v.indexed.atom v.active (v.part hj) (fun i =>
    Detect.available (z i).space.act (z i).k (z i).faithful (z i).fit (j i))

theorem slice : Paired Γ (a := fun i => (z i).slice (j i))
    (fun i => (z i).sliceForms (j i)) :=
  v.indexed.constituent v.active (fun i => (z i).atom (j i)) (v.atom hj)

theorem image : Paired Γ (a := fun i => ((z i).block (j i)).base)
    (fun i => ((z i).block (j i)).forms) :=
  (v.slice hj).actual

end Visible
end Decomposition
end Local

end Node

end GI.LogSquared.FrameRAM
end
