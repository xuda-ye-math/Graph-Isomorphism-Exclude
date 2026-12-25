module

public import Isomorphism.LogSquared.FrameRAM.LocalResidual

@[expose] public section

/-! # The small-active exit with a preserved inventory -/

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
variable {r W u : α → ℕ} {v : α → Node} {l : ∀ i, List (v i).v.P.I}
  {m : ∀ i, (v i).Model} {t : ∀ i, Inventory (v i).profile (r i) (W i) (u i)}

namespace Loaded

theorem codes (z : Loaded Γ (v := v) l m t) (hr : ∀ i, 0 < r i)
    (d : ∀ i, (v i).LeafCover) (x : ∀ i, (v i).H) :
    Panel.Codes Γ (v := fun i => (d i).child (x i)) (r := r) (W := W) (u := u)
      (fun i => residual (t i) (hr i) (d i) (x i)) := by
  intro β Δ e inc y hy
  exact z.value inc (fun i => (y i).val) hy

theorem leaf (main : CFSG) (cv : CoverFacts) (pol : PolarFacts)
    (z : Loaded Γ (v := v) l m t) (fund : Allowance Γ r W) (h : Equipped Γ v)
    (small : ∀ i, (v i).v.active ≤ (v i).z.M) : Solved Γ v := by
  obtain ⟨d,data,hs,hr⟩ := h.enumerate small
  apply CoverLists.solve d h data hs hr
  intro β Δ e inc x w
  let a := fun i => (d (e i)).child (x i)
  let p := fun i => residual (t (e i)) (fund.positive (e i)) (d (e i)) (x i)
  exact Panel.solve main cv pol (v := a) (r := r ∘ e) (W := W ∘ e) (u := u ∘ e) p
    (fund.pull inc) (z.pool.pull inc)
    ((z.pull inc).codes (fun i => fund.positive (e i)) (fun i => d (e i)) x) w

end Loaded
end Local

end Node

end GI.LogSquared.FrameRAM
end
