module

public import Isomorphism.LogSquared.FrameRAM.MovesSelect

@[expose] public section

/-! # Invariant subspaces are detected on the displayed matrices -/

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
open GI.Service GI.RAM.ShortRead GI.RAM.Auxiliary.SingleExponential
open GI.Vector.Affine GI.RAM.First.Quartic.Inflation.Affine
namespace Moves
variable {p : ℕ} [Fact p.Prime] (a : Moves p)

abbrev Keeps (U : Submodule (ZMod p) a.V) :=
  ∀ e ∈ a.steps, U.map e.toLinearMap = U

theorem keeps {U : Submodule (ZMod p) a.V} (h : a.action.Stable U) : a.Keeps U := by
  intro e he
  exact h ⟨e.symm,Subgroup.subset_closure (List.mem_map_of_mem he)⟩

theorem stable {U : Submodule (ZMod p) a.V} (h : a.Keeps U) : a.action.Stable U := by
  let S := fun g : a.V ≃ₗ[ZMod p] a.V => U.map g.symm.toLinearMap = U
  have step (g l : a.V ≃ₗ[ZMod p] a.V) :
      U.map (g*l).symm.toLinearMap =
      (U.map g.symm.toLinearMap).map l.symm.toLinearMap := by
    rw [← Submodule.map_comp]
    rfl
  have one : S 1 := Submodule.map_id U
  rintro ⟨g,hg⟩
  change S g
  change g ∈ Subgroup.closure {x | x ∈ a.labels} at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact h e he
  | one => exact one
  | mul x y _ _ hx hy =>
    unfold S at *
    rw [step,hx,hy]
  | inv x _ hx =>
    have e := step x x⁻¹
    unfold S at hx one
    rwa [mul_inv_cancel,hx,one,eq_comm] at e
end Moves

end Node

end GI.LogSquared.FrameRAM
end
