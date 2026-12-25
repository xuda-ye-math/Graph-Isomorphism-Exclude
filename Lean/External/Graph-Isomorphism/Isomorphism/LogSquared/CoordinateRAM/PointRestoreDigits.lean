module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreMatrixUnits
public import Isomorphism.LogSquared.CoordinateRAM.Determinant
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Restore.Conjugate

@[expose] public section

/-! # Construct the expanded entries from one readable coefficient over the extension -/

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

variable {m : α → ℕ}

def NativeEntries (Γ : Formula.Context α) (s : ∀ i, Fin (m i) → V i) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {a : β → α}, Inclusion Γ Δ a →
    ∀ (j : ∀ i, Fin (m (a i))) (k : ∀ i, Fin (n (a i))),
      Num Δ (fun i => (j i).val) → Num Δ (fun i => (k i).val) →
      Scalar Δ (fun i => c (a i)) (fun i => (b (a i)).repr (s (a i) (j i)) (k i))

theorem digits (hc : Nonunit.Visible Γ c)
    (s : ∀ i, Fin (m i) → V i) (r : NativeEntries c b Γ s) :
    Coefficients c b Γ s := by
  intro β Δ a inc j k j₁ j₂ k₁ k₂
  have q := hc.weaken inc
  have column := Nonunit.basis_row (fun i => c (a i)) (fun i => (j i).2) q.prime q.size j₂
  have d := r inc (fun i => (j i).1) (fun i => (k i).1) j₁ k₁
  exact basis_residue (c := fun i => c (a i)) (r := fun i => (k i).2)
    (q.mul (fun i => c (a i) (j i).2)
      (fun i => (b (a i)).repr (s (a i) (j i).1) (k i).1) column d) k₂

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
