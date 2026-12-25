module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreDigits

@[expose] public section

/-! # Use native coordinates for rank-one rows and conjugation matrices -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open GI.RAM.Quartic GI.FiniteAlgebra.Transport Module
open GI.FiniteAlgebra (Coordinates)
variable {p e n : α → ℕ} [∀ i, Fact (p i).Prime]
    {K V : α → Type} [∀ i, Field (K i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    [∀ i, Algebra (ZMod (p i)) (K i)]
    (c : ∀ i, Basis (Fin (e i)) (ZMod (p i)) (K i))
    (b : ∀ i, Basis (Fin (n i)) (K i) (V i))

open GI.RAM.ShortRead TensorPlay

def ValueAccess (Γ : Formula.Context α) (v : ∀ i, V i) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {a : β → α}, Inclusion Γ Δ a →
    ∀ j : ∀ i, Fin (n (a i)), Num Δ (fun i => (j i).val) →
      Scalar Δ (fun i => c (a i)) (fun i => (b (a i)).repr (v (a i)) (j i))

def ActionAccess (Γ : Formula.Context α) (A : ∀ i, V i ≃ₗ[K i] V i) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {a : β → α}, Inclusion Γ Δ a →
    TensorPlay.Read Δ (fun i => c (a i)) (fun i => b (a i)) (fun i => A (a i))

variable (hc : Nonunit.Visible Γ c) (hn : Num Γ n)
include hc hn

theorem unitRows (v : ∀ i, V i) (h : ValueAccess c b Γ v) :
    NativeEntries c (fun i => unitsBasis (b i)) Γ (fun i => rankOne (b i) (v i)) := by
  intro β Δ a inc j k hj hk
  obtain ⟨r,s⟩ := TensorPlay.halves (hn.weaken inc) k hk
  have low : Num Δ (fun i => (k i).modNat.val) := s
  apply Word.congr (Word.iteEq hj low (h inc (fun i => (k i).divNat) r) (hc.weaken inc).zero)
  intro i
  dsimp only [rankOne]
  rw [rank_entry]
  split <;> rfl

theorem conjugateRows (A : ∀ i, V i ≃ₗ[K i] V i) (h : ActionAccess c b Γ A)
    (l : ActionAccess c b Γ (fun i => (A i).symm)) :
    NativeEntries c (fun i => unitsBasis (b i)) Γ
      (fun i j => (A i).conj (unitsBasis (b i) j)) := by
  intro β Δ a inc j k hj hk
  obtain ⟨r,s⟩ := TensorPlay.halves (hn.weaken inc) j hj
  obtain ⟨u,w⟩ := TensorPlay.halves (hn.weaken inc) k hk
  have f := h inc (fun i => (k i).divNat) (fun i => (j i).divNat) u r
  have g := l inc (fun i => (j i).modNat) (fun i => (k i).modNat) s w
  apply Word.congr ((hc.weaken inc).mul _ _ g f)
  intro i
  exact congrArg (Elimination.row (Coordinates.fromBasis (c (a i))).tests)
    (conjugate_entry (b (a i)) (A (a i)) (j i) (k i)).symm

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
