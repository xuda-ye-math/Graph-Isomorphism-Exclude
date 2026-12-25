module

public import Isomorphism.LogSquared.FrameRAM.LocalPanel

@[expose] public section

/-! # Indexing the surviving passive sites -/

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
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open DualAxis GI.Service
namespace Panel
variable {r W u : α → ℕ} {v : α → Node} {p : ∀ i, Panel (v i) (r i) (W i) (u i)}
variable (h : ListRead Γ (fun i => (p i).stock.pool))
include h

theorem count : Num Γ (fun i => (p i).order.sites.rows.length) :=
  h.count.congr fun _ => List.length_map _

theorem get {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e)
    (j : ∀ i, Supported (p (e i)).stock.recd.B)
    (hj : Num Δ (fun i => Roster.rank (p (e i)).order.sites (j i))) :
    Seen Δ (fun i => (p (e i)).stock.back (j i)) := by
  let k := fun i => (Roster.position (p (e i)).stock.sites (j i)).cast
    (List.length_map (p (e i)).stock.back).symm
  have w := h.atIndex inc k hj
  exact Eq.mp (congrArg (Seen Δ) (funext fun i => (p (e i)).atSite (j i))) w

theorem read : RegularOrder.Read Γ (fun i => (p i).order) := by
  refine ⟨count h,Num.const Γ 1,?_⟩
  intro β Δ e inc j hj
  exact (get h inc (fun i => (p (e i)).order.sites.rows.get (j i))
    (hj.congr fun _ => (Roster.rank_at _ _).symm)).order

theorem lengths :
    Letters.Lengths Γ (fun i => (p i).order.sites) (fun i => (p i).ink.vec) ∧
    Letters.Lengths Γ (fun i => (p i).order.sites) (fun i => (p i).ink.dual) := by
  refine ⟨⟨count h,?_⟩,⟨count h,?_⟩⟩
  · intro β Δ e inc j hj
    exact (get h inc j hj).degree
  · intro β Δ e inc j hj
    exact (get h inc j hj).length

end Panel
end Local

end Node

end GI.LogSquared.FrameRAM
end
