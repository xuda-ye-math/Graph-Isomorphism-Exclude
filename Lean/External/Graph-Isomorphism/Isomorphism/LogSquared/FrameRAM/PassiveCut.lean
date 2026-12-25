module

public import Isomorphism.LogSquared.FrameRAM.PassiveBorders

@[expose] public section

/-! # Split off all active labels with a separately measured index -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}
open GI.LogSquared.Wide.Wire.CoordinatePlay

theorem residual_index (v : Node) : v.residual.index ≤ 2^v.v.active :=
  leaf_index v.labels v.v.P.u v.v.P.size

theorem Equipped.cut (h : Equipped Γ a) {cap : α → ℕ} (b : Num Γ cap)
    (order : ∀ i, (a i).residual.index ≤ cap i)
    (next : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ v : β → Node, Equipped Δ v →
        (∀ i, (a (e i)).profile.Restricts (v i).profile) →
        (∀ i, (v i).Unmarked) → Solved Δ v) : Solved Γ a := by
  have all := h
  obtain ⟨_,_,_,_,_,entry,_⟩ := h
  obtain ⟨d,hs,hr⟩ := entry.toData.lists (fun i => (a i).residual)
    entry.toSites.test b order
  apply CoverLists.solve d all entry.toData hs hr
  intro β Δ e inc t w
  exact next inc _ w (fun i => (d (e i)).sub (t i)) (fun i => (d (e i)).unmarked (t i))

open Profile.Layout DualAxis
variable {r W u : α → ℕ}

theorem SmallService.cut (f : SmallService Γ r W u) (hr : ∀ i, 0 < r i)
    {cap : α → ℕ} (b : Num Γ cap) (order : ∀ i, (a i).residual.index ≤ cap i)
    (family : ∀ i, (a i).profile.Single (r i) (W i) (u i)) (w : Equipped Γ a) :
    Solved Γ a := by
  apply w.cut b order
  intro β Δ e inc v h sub zero
  exact h.terminalBranch (fun i => hr (e i)) (fun i => (sub i).single (family (e i)))
    zero (fun x p m R => f inc v x p m R (fun i => hr (e i)) zero)

end Node

end GI.LogSquared.FrameRAM
end
