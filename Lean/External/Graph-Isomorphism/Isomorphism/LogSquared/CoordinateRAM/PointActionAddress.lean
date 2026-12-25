module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionColumns

@[expose] public section

/-! # Locate product coordinates by a slot name rather than a dependent cast -/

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

variable {H : α → Type} [∀ i, Group (H i)]
    (M : ∀ i, TensorMotion (K i) (W i) (H i)) (g : ∀ i, H i)

def Address (Γ : Formula.Context α) (x : ∀ i, X i) : Prop :=
  Num Γ (fun i => ((hl i).orderEquiv.symm (x i)).val)

omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem getAddress (j : ∀ i, Fin (l i).length) (hj : Num Γ (fun i => (j i).val)) :
    Address hl Γ (fun i => (l i).get (j i)) := by
  apply hj.congr
  intro i
  exact congrArg Fin.val ((hl i).orderEquiv.symm_apply_apply (j i)).symm

variable [∀ i x, NeZero (w i x)]
include B d in
theorem namedDigit (hm : Num Γ m) (hs : Num Γ (fun i => (l i).length))
    (hw : Radix.Entries (Γ := Γ) w l)
    (r : ∀ i, Fin (indices (w i) (l i)).length) (hr : Num Γ (fun i => (r i).val))
    (x : ∀ i, X i) (hx : Address hl Γ x) :
    Num Γ (fun i => ((columnIndex (w := w) hl i).symm (r i) (x i)).val) := by
  apply (readDigit B d hl hm hs hw r hr (fun i => (hl i).orderEquiv.symm (x i)) hx).congr
  intro i
  exact congrArg (fun z => ((columnIndex (w := w) hl i).symm (r i) z).val)
    ((hl i).orderEquiv.apply_symm_apply (x i))

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
