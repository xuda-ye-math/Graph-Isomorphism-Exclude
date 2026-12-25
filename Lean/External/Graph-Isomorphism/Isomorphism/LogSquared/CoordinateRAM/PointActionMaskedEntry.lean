module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionBidirectional

@[expose] public section

/-! # Evaluate a term of the local conjugation formula -/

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

theorem readTerm (t : ∀ i u, Fin (w i u)) (ht : Digits hl Γ t) :
    TensorPlay.Scalar Γ b (fun i => summand (B i) (T i) (x i) (y i) (j i) (q i)
      (r i) (s i) (fun _ => 0) (t i)) := by
  have hz : Digits hl Γ (fun i x => (0 : Fin (w i x))) := zeroDigits (w := w) (Γ := Γ) hl
  have f := entryFromPairs B d hl (fun i => (T i).toLinearMap) a.visible a.size a.pairs a.forward t ht
    (fun i => Function.update (fun x => (0 : Fin (w i x))) (y i) (s i))
    (changeDigit hl (fun i x => (0 : Fin (w i x))) hz y hy s hs)
  have g := entryFromPairs B d hl (fun i => (T i).symm.toLinearMap) a.visible a.size a.pairs a.backward
    (fun i => Function.update (fun x => (0 : Fin (w i x))) (y i) (r i))
    (changeDigit hl (fun i x => (0 : Fin (w i x))) hz y hy r hr)
    (fun i => Function.update (t i) (x i) (j i)) (changeDigit hl t ht x hx j hj)
  have eq := ht (show Inclusion Γ Γ id from ⟨id,fun _ _ => rfl⟩) x hx
  unfold TensorPlay.Scalar at f g ⊢
  apply (Word.iteEq eq hq (a.visible.mul _ _ f g) a.visible.zero).congr
  intro i
  dsimp only [summand,id,LinearEquiv.coe_coe]
  by_cases he : t i (x i) = q i
  · rw [ite_eq_left (congrArg Fin.val he), ite_eq_left he]
  rw [ite_eq_right (mt Fin.ext he), ite_eq_right he]

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
