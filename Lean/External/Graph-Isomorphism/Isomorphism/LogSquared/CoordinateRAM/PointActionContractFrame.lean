module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionContractSum

@[expose] public section

/-! # Read all conjugates of single-slot units from the global action -/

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

variable (x y : ∀ i, X i) (f : ∀ i, W i (x i) ≃ₗ[K i] W i (y i))

def MatchesFrame : Prop :=
  ∀ i (A : End (K i) (W i (x i))),
    (T i).symm.conj (slot (K i) (W i) (x i) A) =
      slot (K i) (W i) (y i) ((f i).conj A)

theorem readConjugation (hn : ∀ i, m i ≠ 0) (a : Bidirectional B d hl T Γ b)
    (hx : Address hl Γ x) (hy : Address hl Γ y) (hf : MatchesFrame T x y f) :
    FramePlay.Conjugation (fun i => B i (x i)) (fun i => B i (y i)) f Γ b := by
  let _ : ∀ i z, NeZero (w i z) := fun i => positiveWidth (B i) (d i) (hn i)
  intro β Δ e inc j q hj hq r s hr hs
  have v := readSum (fun i => B (e i)) (fun i => d (e i)) (fun i => hl (e i))
    (fun i => T (e i)) (restrictBoth B d hl T a inc)
    (fun i => x (e i)) (fun i => y (e i)) (Num.weaken hx inc) (Num.weaken hy inc)
    j q hj hq r s hr hs
  apply Word.congr v
  intro i
  apply congrArg (row (Coordinates.fromBasis (b (e i))).tests)
  dsimp only
  rw [sum_columns,hf (e i),slot_digit]
  rfl

end TensorEntry

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
