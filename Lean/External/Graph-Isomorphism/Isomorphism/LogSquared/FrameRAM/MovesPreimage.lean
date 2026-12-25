module

public import Isomorphism.LogSquared.FrameRAM.MovesSpace

@[expose] public section

/-! # Invariant intervals are visible in the quotient -/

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
open BasisRAM GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
variable {p : ℕ} [Fact p.Prime] {a : Moves p} (u : a.Space)

namespace Space
variable (e : a.V ≃ₗ[ZMod p] a.V) (he : e ∈ a.steps)
    (X : Submodule (ZMod p) a.V)

theorem forward :
    (X.map u.U.mkQ).map (u.reduce e he).toLinearMap =
      (X.map e.toLinearMap).map u.U.mkQ := by
  rw [← Submodule.map_comp,← Submodule.map_comp]
  rfl

theorem image (h : a.Keeps X) : u.up.Keeps (X.map u.U.mkQ) := by
  intro g hg
  obtain ⟨f,hf,rfl⟩ := List.mem_pmap.mp hg
  exact (u.forward f hf X).trans (congrArg (Submodule.map u.U.mkQ) (h f hf))

variable (W : Submodule (ZMod p) u.up.V)
theorem preimage (h : u.up.Keeps W) : a.Keeps (W.comap u.U.mkQ) := by
  intro f hf
  have k := h (u.reduce f hf) (List.mem_pmap.mpr ⟨f,hf,rfl⟩)
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact k.le ⟨_,hy,rfl⟩
  intro hx
  obtain ⟨y,rfl⟩ := f.surjective x
  have h' : u.reduce f hf (u.U.mkQ y) ∈ W := hx
  obtain ⟨z,hz,hzy⟩ := k.ge h'
  have eq := (u.reduce f hf).injective hzy
  exact ⟨y,show u.U.mkQ y ∈ W from eq ▸ hz,rfl⟩
end Space
end Moves

end Node

end GI.LogSquared.FrameRAM
end
