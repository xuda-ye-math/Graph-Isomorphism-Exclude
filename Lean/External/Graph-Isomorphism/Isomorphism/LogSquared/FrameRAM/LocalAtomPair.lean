module

public import Isomorphism.LogSquared.FrameRAM.LocalAtomSlice

@[expose] public section

/-! # Reading the common simple image on the paired covers -/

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

theorem mark (x : ∀ i, ((z i).block (j i)).base.G)
    (hx : Label Γ (a := fun i => ((z i).block (j i)).base) x) :
    MatchPlay.Mark Γ (fun i => ((z i).block (j i)).deck)
      (fun i => ((z i).block (j i)).q (x i)) := by
  have a₀ := (v.slice hj).toRead.fromRange x hx
  have b₀ := (v.initial.factorTable (k := fun i => (z i).k) v.fund.radius hj).descend
    (fun i => ((z i).slice (j i)).squash.rep (x i)) a₀
  apply v.initial.simpleMark (k := fun i => (z i).k) v.fund.radius hj
    (fun i => ((z i).block (j i)).q (x i))
  apply b₀.congr
  intro i
  rw [(z i).lift (j i) (x i), Space.simple_rank]
  rfl

theorem block : Coupled.Visible Γ (fun i => (z i).block (j i)) := by
  refine ⟨v.image hj,v.initial.selected (k := fun i => (z i).factors) v.fund.radius hj,?_⟩
  intro β Δ e inc x hx
  exact (v.pull inc).mark (j := fun i => j (e i)) (hj.weaken inc) x hx

end Visible
end Decomposition
end Local

end Node

end GI.LogSquared.FrameRAM
end
