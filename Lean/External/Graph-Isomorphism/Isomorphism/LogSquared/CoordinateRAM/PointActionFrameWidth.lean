module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionFrameBoth

@[expose] public section

/-! # A frame preserves the width even at a zero-dimensional slot -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module GI.LogSquared.Coordinates.FrameScale
open GI.RAM.First.Quartic.Inflation.Affine
namespace FramePlay
theorem Port.sameWidth {F : Type} [Field F] {n : ℕ} (v : Port F n) : n = v.m := by
  have h := v.frame.finrank_eq
  rwa [finrank_eq_card_basis v.slot,finrank_eq_card_basis v.rep,
    Fintype.card_fin,Fintype.card_fin] at h

variable {K : α → Type} [∀ i, Field (K i)]
    (z : ∀ i, TensorEntry.Grid (K i))

theorem namedWidth (h : Radix.Entries (Γ := Γ) (fun i => (z i).width) (fun i => (z i).l))
    (x : ∀ i, (z i).X) (hx : TensorEntry.Address (fun i => (z i).hl) Γ x)
    (v : ∀ i, Port (K i) ((z i).width (x i))) :
    Num Γ (fun i => (v i).m) := by
  have inc : Inclusion Γ Γ (fun i => i) := ⟨id,fun _ _ => rfl⟩
  apply (h _ inc (fun i => (z i).hl.orderEquiv.symm (x i)) hx).congr
  intro i
  exact (congrArg (z i).width ((z i).hl.orderEquiv.apply_symm_apply (x i))).trans
    (v i).sameWidth

end FramePlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
