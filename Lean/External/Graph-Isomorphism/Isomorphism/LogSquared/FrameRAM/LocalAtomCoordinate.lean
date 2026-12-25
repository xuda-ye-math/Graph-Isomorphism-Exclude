module

public import Isomorphism.LogSquared.FrameRAM.LocalAtomAccount

@[expose] public section

/-! # Evaluating a simple coordinate on the simultaneous inner subgroup -/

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

theorem coordinate (x : ∀ i, (z i).site.K)
    (hx : Label Γ (a := fun i => (z i).space) (fun i => (x i).val)) :
    MatchPlay.Mark Γ (fun i => ((z i).block (j i)).deck)
      (fun i => (z i).site.p ((z i).site.read (x i)) (j i)) := by
  have q := v.initial.reader (k := fun i => (z i).k) v.fund.radius
    (fun i => (z i).faithful) x hx
  have b := (v.initial.factorTable (k := fun i => (z i).k) v.fund.radius hj).descend
    (fun i => (z i).site.read (x i)) q
  apply v.initial.simpleMark (k := fun i => (z i).k) v.fund.radius hj
    (fun i => (z i).site.p ((z i).site.read (x i)) (j i))
  apply b.congr
  intro i
  exact (Space.simple_rank _ _ _ _).symm

end Visible
end Decomposition
end Local

end Node

end GI.LogSquared.FrameRAM
end
