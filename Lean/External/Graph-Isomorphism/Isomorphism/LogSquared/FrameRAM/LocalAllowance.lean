module

public import Isomorphism.LogSquared.FrameRAM.LocalGenerators

@[expose] public section

/-! # A uniform reserve for all regular panels of a root -/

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

structure Allowance (Γ : Formula.Context α) (r W : α → ℕ) : Prop where
  radius : Num Γ r
  width : Num Γ W
  positive : ∀ i, 0 < r i
  space : ∃ n, Num Γ n ∧ ∀ i, 2^(W i + (r i)^2) ≤ n i
  fits : ∀ i, W i ≤ 2^r i * r i

theorem Allowance.pull (h : Allowance Γ r W) {β : Type} {Δ : Formula.Context β}
    {e : β → α} (inc : Inclusion Γ Δ e) : Allowance Δ (r ∘ e) (W ∘ e) := by
  obtain ⟨n,f,b⟩ := h.space
  exact ⟨h.radius.weaken inc,h.width.weaken inc,fun i => h.positive (e i),
    ⟨n ∘ e,f.weaken inc,fun i => b (e i)⟩,fun i => h.fits (e i)⟩

theorem Panel.solve (main : CFSG) (cv : CoverFacts) (pol : PolarFacts)
    (p : ∀ i, Panel (v i) (r i) (W i) (u i)) (fund : Allowance Γ r W)
    (h : ListRead Γ (fun i => (p i).stock.pool)) (c : Panel.Codes Γ p)
    (w : Equipped Γ v) : Solved Γ v := by
  obtain ⟨_,_,_,_,_,z,_,_,_,_,alg⟩ := w
  obtain ⟨_,hw,fit⟩ := fund.space
  exact PassiveView.numberedSolver (fun i => (p i).view) (Panel.read (p := p) h)
    z.toData (Panel.generators (p := p) h z.toData c) fund.radius fund.width hw fit
    (k := fun i => 2^r i) (fun _ => le_rfl) fund.fits (Panel.tests (p := p) h) alg main cv pol
end Local

end Node

end GI.LogSquared.FrameRAM
end
