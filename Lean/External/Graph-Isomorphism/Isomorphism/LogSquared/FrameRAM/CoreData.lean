module

public import Isomorphism.LogSquared.FrameRAM.CoreTail

@[expose] public section

/-! # Pass the measured cyclic data and all site tests to the residual call -/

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

variable {l : ∀ i, List (a i).v.P.I} {ys : ∀ i, List (a i).Y}
    (z : ∀ i, GeneratorCoset (a i).H)
    (K : ∀ i, Subgroup ((a i).ambient (z i))) (s : ∀ i, Seeds (K i))
    (hr : Scan.Table Γ (fun i => (a i).act (z i).rep))
    (hs : PermList Γ (fun i => (s i).entries.map ((a i).act.comp ((a i).embed (z i) (K i)))))
local notation "child" => (fun i => tailNode (a i) (z i) (K i) (s i))

include hs hr in
theorem Data.descend (h : Data Γ a) : Data Γ child := by
  have r : Scan.Table Γ (fun i => (a i).act (z i).rep⁻¹) :=
    Word.congr (hr.inv h.degree) fun i => by simp only [map_inv]
  have y := h.move (e := id) (Δ := Γ) ⟨id,fun _ _ => rfl⟩
    (fun i => (z i).rep⁻¹) _ r h.right
  refine ⟨h.field,h.n,h.m,h.degree,hs,h.left,y,?_,?_⟩
  · intro β Δ e inc g v hg hv
    exact h.move inc (fun i => (a (e i)).embed (z (e i)) (K (e i)) (g i)) v hg hv
  intro β Δ e inc j v hj hv
  exact h.applyCoeff inc j v hj hv

theorem PointsRead.descend (p : PointsRead Γ a ys) : PointsRead Γ child ys := by
  refine ⟨p.full,p.count,?_⟩
  intro β Δ e inc j hj g hg
  exact p.tests inc j hj (fun i => (a (e i)).embed (z (e i)) (K (e i)) (g i)) hg

include hs hr in
theorem Entry.descend (h : Entry Γ a l) : Entry Γ child l := by
  refine ⟨h.toData.descend z K s hr hs,⟨⟨h.full,h.count,?_⟩,h.distinct,h.weight⟩,
    h.cutoff,h.cap⟩
  · intro β Δ e inc g j hg hj
    exact h.idle inc (fun i => (a (e i)).embed (z (e i)) (K (e i)) (g i)) j hg hj

end Node

end GI.LogSquared.FrameRAM
end
