module

public import Isomorphism.LogSquared.FrameRAM.CascadeClose

@[expose] public section

/-! # Realize a positive frame, including the empty and strict exits -/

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
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open GI.Service Support
variable {r : α → Root} {a : α → Node} {j : ∀ i, Trail (r i).a (a i)} {p : ∀ i, (a i).Model}
variable {l : ∀ i, List (a i).v.P.I} {k : α → ℕ} {f : α → Policy}

theorem smallReturn (ends : Ends Γ (fun i => (r i).Q)) (u : Prepared Γ r a j p)
    (f : α → Policy)
    (h : ∀ i, (a i).v.active ≤ (a i).z.M) : Return Γ r a f := by
  have v := ends.leaf (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩
    a (fun i => (u.fits i).ok) u.equipped u.pos h
  obtain ⟨z,w⟩ := v.shortReply u.localBase.entry.degree
  exact ⟨fun _ => [],_,done w,fun i => ⟨⟨z i,rfl⟩,by simp,budgetPositive (u.pos i)⟩⟩

set_option maxHeartbeats 550000 in
theorem largeReturn (main : CFSG) (ends : Ends Γ (fun i => (r i).Q)) (u : Prepared Γ r a j p)
    (f : α → Policy)
    (h : ∀ i, (a i).z.M < (a i).v.active) : Return Γ r a f := by
  have b : Entry Γ a (orders j) := u.localBase.entry
  obtain ⟨s,g,t,c⟩ := schedule main f u h (b.spans u.scale)
  let X := fun i => (a i).output (swept (screens (g i)))
  have z : Stage Γ (fun i => dialogue (f i) (actual (s i) (g i))) X := by
    intro β Δ e inc
    exact runSweep b (b.spans u.scale) t inc
  have inc : Inclusion Γ (Γ.adjoin X) id := ⟨some,fun _ _ => rfl⟩
  have v := (u.pull inc).close (ends.pull inc) h g (Word.input (Γ.adjoin X) none)
  obtain ⟨q,w⟩ := v.shortReply (b.degree.weaken inc)
  refine ⟨fun i => actual (s i) (g i),_,after z w,?_⟩
  intro i
  exact ⟨⟨q i,rfl⟩,total (c i) (u.pos i)
    (Filters.accounted (g i) (b.distinct i) (b.full i) (h i) rfl)⟩
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
