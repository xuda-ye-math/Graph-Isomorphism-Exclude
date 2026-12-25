module

public import Isomorphism.LogSquared.FrameRAM.SweepApply

@[expose] public section

/-! # Read the subgroup and shifted target out of the evolving coset -/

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
    (hr : Scan.Table Γ (fun i => (a i).act (z i).rep))
    (hs : PermList Γ (fun i => (z i).generators.map (a i).act))
local notation "child" => (fun i => current (a i) (z i))

include hs hr in
theorem Data.onCurrent (h : Data Γ a) : Data Γ child := by
  have r : Scan.Table Γ (fun i => (a i).act (z i).rep⁻¹) :=
    Word.congr (hr.inv h.degree) fun i => by simp only [map_inv]
  have y := h.move (e := id) (Δ := Γ) ⟨id,fun _ _ => rfl⟩
    (fun i => (z i).rep⁻¹) _ r h.right
  have short : PermList Γ (fun i => (compressGenerators (z i).generators).map (a i).act) :=
    Word.congr (hs.compressed h.degree) fun i => congrArg (Codec.permutation _).list.put
      (Window.compress_map (a i).act (a i).faithful groupMember_spec groupMember_spec _)
  refine ⟨h.field,h.n,h.m,h.degree,?_,h.left,y,?_,?_⟩
  · apply Word.congr short
    intro i
    change _ = (Codec.permutation _).list.put (((a i).seeded (z i)).entries.map
      ((a i).repr ((a i).ambient (z i))))
    simp only [seeded,asMembers,List.map_map]
    exact congrArg (Codec.permutation _).list.put
      (List.attach_map_val (l := compressGenerators (z i).generators) (f := ⇑(a i).act)).symm
  · intro β Δ e inc g v hg hv
    exact h.move inc (fun i => (g i).val) v hg hv
  intro β Δ e inc j v hj hv
  exact h.applyCoeff inc j v hj hv

theorem PointsRead.onCurrent (p : PointsRead Γ a ys) : PointsRead Γ child ys := by
  refine ⟨p.full,p.count,?_⟩
  intro β Δ e inc j hj g hg
  exact p.tests inc j hj (fun i => (g i).val) hg

include hs hr in
theorem Entry.onCurrent (h : Entry Γ a l) : Entry Γ child l := by
  refine ⟨h.toData.onCurrent z hr hs,⟨⟨h.full,h.count,?_⟩,h.distinct,h.weight⟩,
    h.cutoff,h.cap⟩
  · intro β Δ e inc g j hg hj
    exact h.idle inc (fun i => (g i).val) j hg hj

end Node

end GI.LogSquared.FrameRAM
end
