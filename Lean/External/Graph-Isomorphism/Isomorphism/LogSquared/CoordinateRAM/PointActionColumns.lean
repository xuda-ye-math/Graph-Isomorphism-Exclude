module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionSize

@[expose] public section

/-! # Number the ordered product basis and extract digits within the displayed rank -/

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

variable [∀ i x, NeZero (w i x)]

def columnIndex (i : α) : (∀ x, Fin (w i x)) ≃ Fin (indices (w i) (l i)).length :=
  (indices_listing (w i) (hl i)).orderEquiv.symm

include B d hl

theorem countColumns (hm : Num Γ m) : Num Γ (fun i => (indices (w i) (l i)).length) :=
  hm.congr fun i => (columnCount (B i) (d i) (hl i)).symm

theorem readDigit (hm : Num Γ m) (hs : Num Γ (fun i => (l i).length))
    (hw : Radix.Entries (Γ := Γ) w l)
    (r : ∀ i, Fin (indices (w i) (l i)).length) (hr : Num Γ (fun i => (r i).val))
    (j : ∀ i, Fin (l i).length) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => ((columnIndex (w := w) hl i).symm (r i) ((l i).get (j i))).val) :=
  Radix.digit w l hm (fun i => (columnCount (B i) (d i) (hl i)).le)
    hw hs (fun i => (hl i).nodup) (k := r) hr (j := j) hj

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
