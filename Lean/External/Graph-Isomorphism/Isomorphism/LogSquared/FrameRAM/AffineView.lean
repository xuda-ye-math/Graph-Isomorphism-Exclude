module

public import Isomorphism.LogSquared.FrameRAM.AffineFrame

@[expose] public section

/-! # All input data for the single comparison after a successful slice -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.Auxiliary.Common Blocks Blocks.Sections
namespace Bands
open GI.LogSquared.Wide.Wire.CoordinatePlay
variable {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {A G : α → Type} [∀ i, Ring (A i)] [∀ i, Group (G i)]
    [∀ i, Algebra (ZMod (p i)) (A i)] {M : ∀ i, Layer (A i) (ZMod (p i)) (G i)}
    {d : ∀ i, Data (M i)}

variable {u : ∀ i, Stacks.Host (G i)}

namespace Frame
variable (h : Frame Γ d u)
include h

variable [∀ i, Finite (G i)]
    {c : ∀ i, GeneratorCoset (G i)} (hc : ∀ i, Data.matched (M i) (c i))
    (hr : Scan.Table Γ (fun i => (u i).act (c i).rep))
    (hs : PermList Γ (fun i => (c i).generators.map (u i).act))

include hr hs in
theorem affine :
    Homogeneous.Call.View Γ (fun i => (d i).affineJob (c i) (hc i) (u i)) := by
  have inv : Scan.Table Γ (fun i => (u i).act (c i).rep⁻¹) :=
    Word.congr (hr.inv h.degree) fun i => by simp only [map_inv]
  have target := h.move (e := id) (Δ := Γ) ⟨id,fun _ _ => rfl⟩
    (fun i => (c i).rep⁻¹) inv _ h.target
  refine ⟨h.band.base.prime,(h.band.delta h.source).source.size,h.degree,
    Transversal.generators (fun i => (u i).act) (fun i => (u i).faithful)
      c h.degree hs (fun _ => groupMember) (fun _ => groupMember_spec),
    h.band.originWord h.source,h.band.shiftWord h.source hc target,?_⟩
  intro β Δ e inc g x hg hx
  have f := h.pull inc
  exact f.band.homogeneous f.source (fun i => hc (e i)) g
    (f.action (fun i => (g i).val) hg) x hx

end Frame
end Bands

end GI.LogSquared.FrameRAM
end
