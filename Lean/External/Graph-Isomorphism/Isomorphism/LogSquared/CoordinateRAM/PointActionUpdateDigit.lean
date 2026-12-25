module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionTraceRead

@[expose] public section

/-! # Replace a single digit in a readable product column -/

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

variable {X : α → Type} [∀ i, DecidableEq (X i)] {w : ∀ i, X i → ℕ}
    {l : ∀ i, List (X i)} (hl : ∀ i, Listing (l i))

theorem changeDigit (t : ∀ i x, Fin (w i x)) (ht : Digits hl Γ t)
    (x : ∀ i, X i) (hx : Address hl Γ x)
    (j : ∀ i, Fin (w i (x i))) (hj : Num Γ (fun i => (j i).val)) :
    Digits hl Γ (fun i => Function.update (t i) (x i) (j i)) := by
  intro β Δ e inc y hy
  apply (Num.iteEq hy (Num.weaken hx inc) (hj.weaken inc) (ht inc y hy)).congr
  intro i
  dsimp only
  split
  · rename_i h
    have he := (hl (e i)).orderEquiv.symm.injective (Fin.ext h)
    rw [he,Function.update_self]
  · rename_i h
    have he : y i ≠ x (e i) := fun k => h (congrArg
      (fun z => ((hl (e i)).orderEquiv.symm z).val) k)
    rw [Function.update_of_ne he]

omit [∀ i, DecidableEq (X i)] in
theorem zeroDigits [∀ i x, NeZero (w i x)] :
    Digits hl Γ (fun i x => (0 : Fin (w i x))) := by
  intro β Δ e inc y hy
  exact Num.const Δ 0

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
