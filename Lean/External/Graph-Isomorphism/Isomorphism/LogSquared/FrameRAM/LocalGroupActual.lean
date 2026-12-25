module

public import Isomorphism.LogSquared.FrameRAM.LocalGroupRange

@[expose] public section

/-! # Multiplication, action and dual queries in the image table -/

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

theorem Space.rep_mul (b : Space) (g h : b.act.range) :
    b.squash.send (b.squash.rep g * b.squash.rep h) = g * h := by
  exact (map_mul b.act.rangeRestrict _ _).trans (congrArg₂ (· * ·)
    (b.squash.right g) (b.squash.right h))

theorem Space.rep_act (b : Space) (g : b.act.range) :
    b.act (b.squash.rep g) = g.val := congrArg b.act.range.subtype (b.squash.right g)

theorem Read.inRange (d : Read Γ a) (hg : Label Γ g) :
    Label Γ (a := fun i => (a i).actual) (fun i => (a i).act.rangeRestrict (g i)) :=
  d.squash.descend g hg

theorem Read.fromRange (d : Read Γ a) (x : ∀ i, (a i).act.range)
    (hx : Label Γ (a := fun i => (a i).actual) x) :
    Label Γ (a := a) (fun i => (a i).squash.rep (x i)) :=
  d.squash.ascend x hx

theorem Paired.actual (d : Paired Γ f) :
    Paired Γ (a := fun i => (a i).actual) (fun i => f i) := by
  refine ⟨⟨d.toRead.squash.length,d.degree,?_,?_,?_,?_⟩,d.length,?_⟩
  · intro β Δ e inc x y z hx hy hz
    have m := d.toRead.pull inc
    have r := m.inRange (m.mul (m.fromRange x hx) (m.fromRange y hy))
    refine Read.equalLabel (g := fun i => x i * y i) ?_ hz
    apply r.congr
    exact fun i => congrArg (Roster.rank (a (e i)).squash.after)
      ((a (e i)).rep_mul (x i) (y i))
  · intro β Δ e inc
    exact d.plus inc
  · intro β Δ e inc
    exact d.line inc
  · intro β Δ e inc g hg x y hx hy
    apply (d.image inc _ ((d.toRead.pull inc).fromRange g hg) x y hx hy).congr
    intro i
    exact congrArg (fun z : (a (e i)).V ≃ₗ[(a (e i)).F] (a (e i)).V =>
      bit (z (x i) = y i)) ((a (e i)).rep_act (g i))
  · intro β Δ e inc
    exact d.vanishes inc
end Local

end Node

end GI.LogSquared.FrameRAM
end
