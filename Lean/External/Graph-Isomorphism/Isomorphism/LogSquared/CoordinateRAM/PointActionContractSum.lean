module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionMaskedEntry

@[expose] public section

/-! # Charge exactly one sum over the product columns -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra Module GI.RAM.Quartic.Elimination
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open scoped TensorProduct
namespace TensorEntry
variable {p k : α → ℕ} [∀ i, Fact (p i).Prime]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {b : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}

variable {X : α → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {W : ∀ i, X i → Type} [∀ i x, AddCommGroup (W i x)] [∀ i x, Module (K i) (W i x)]
    {w : ∀ i, X i → ℕ} (B : ∀ i x, Basis (Fin (w i x)) (K i) (W i x))
    {m : α → ℕ} (d : ∀ i, Basis (Fin (m i)) (K i) (⨂[K i] x, W i x))
    {l : ∀ i, List (X i)} (hl : ∀ i, Listing (l i))

open GI.Vector.Coordinates.Decompose

variable (T : ∀ i, (⨂[K i] x, W i x) ≃ₗ[K i] (⨂[K i] x, W i x))
open GI.LogSquared.Coordinates.FrameScale

variable [∀ i x, NeZero (w i x)] (a : Bidirectional B d hl T Γ b)
    (x y : ∀ i, X i) (hx : Address hl Γ x) (hy : Address hl Γ y)
    (j q : ∀ i, Fin (w i (x i))) (hj : Num Γ (fun i => (j i).val))
    (hq : Num Γ (fun i => (q i).val))
    (r s : ∀ i, Fin (w i (y i))) (hr : Num Γ (fun i => (r i).val))
    (hs : Num Γ (fun i => (s i).val))

include a hx hy hj hq hr hs

theorem readSum :
    TensorPlay.Scalar Γ b (fun i => ∑ u, summand (B i) (T i) (x i) (y i)
      (j i) (q i) (r i) (s i) (fun _ => 0) ((columnIndex (w := w) hl i).symm u)) := by
  apply fieldSum a.visible (countColumns B d hl a.size)
    (fun i u => summand (B i) (T i) (x i) (y i) (j i) (q i) (r i) (s i)
      (fun _ => 0) ((columnIndex (w := w) hl i).symm u))
  intro β Δ e inc u hu
  have k := restrictBoth B d hl T a inc
  exact readTerm (fun i => B (e i)) (fun i => d (e i)) (fun i => hl (e i))
    (fun i => T (e i)) k (fun i => x (e i)) (fun i => y (e i))
    (Num.weaken hx inc) (Num.weaken hy inc)
    (fun i => j (e i)) (fun i => q (e i)) (hj.weaken inc) (hq.weaken inc)
    (fun i => r (e i)) (fun i => s (e i)) (hr.weaken inc) (hs.weaken inc)
    (fun i => (columnIndex (w := w) hl (e i)).symm (u i))
    (columnDigits (fun i => B (e i)) (fun i => d (e i)) (fun i => hl (e i))
      k.size k.length k.widths u hu)

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
