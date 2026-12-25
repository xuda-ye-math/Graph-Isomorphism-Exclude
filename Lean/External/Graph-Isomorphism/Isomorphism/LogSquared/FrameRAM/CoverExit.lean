module

public import Isomorphism.LogSquared.FrameRAM.CoverKernel

@[expose] public section

/-! # Pass the exact small active image to comparisons on passive subgroups -/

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

abbrev LeafCover (v : Node) := CoverLists v v.residual (2^v.z.M)

theorem Equipped.enumerate (h : Equipped Γ a)
    (small : ∀ i, (a i).v.active ≤ (a i).z.M) :
    ∃ d : ∀ i, (a i).LeafCover, Data Γ a ∧
      PermList Γ (fun i => (d i).basis.map (a i).act) ∧
      PermList Γ (fun i => (d i).reps.map (a i).act) := by
  obtain ⟨_,_,_,_,_,entry,_⟩ := h
  obtain ⟨d,hs,hr⟩ := entry.toData.lists (fun i => (a i).residual)
    entry.toSites.test entry.cap (fun i => ((a i).v.enumeration (small i)).2)
  exact ⟨d,entry.toData,hs,hr⟩

theorem Equipped.smallCase (h : Equipped Γ a)
    (small : ∀ i, (a i).v.active ≤ (a i).z.M)
    (next : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ v : β → Node, Equipped Δ v →
        (∀ i, (a (e i)).profile.Restricts (v i).profile) →
        (∀ i, (v i).v.d = (a (e i)).v.d) →
        (∀ i, (v i).Unmarked) → Solved Δ v) :
    Solved Γ a := by
  obtain ⟨d,data,hs,hr⟩ := h.enumerate small
  apply CoverLists.solve d h data hs hr
  intro β Δ e inc t w
  exact next inc _ w (fun i => (d (e i)).sub (t i))
    (fun i => (d (e i)).dimension (t i)) (fun i => (d (e i)).unmarked (t i))

end Node

end GI.LogSquared.FrameRAM
end
