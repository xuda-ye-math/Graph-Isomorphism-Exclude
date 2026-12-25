module

public import Isomorphism.LogSquared.FrameRAM.ColumnNormalize
public import Isomorphism.LogSquared.FrameRAM.ColumnAction

@[expose] public section

/-! # Normalize an action entry over a displayed field even when the dimension can be zero -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
namespace ColumnRows
variable {p e m : α → ℕ} [∀ i, Fact (p i).Prime]
    {K G : α → Type} [∀ i, Field (K i)] [∀ i, Group (G i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {c : ∀ i, Basis (Fin (e i)) (ZMod (p i)) (K i)}
    (h : Nonunit.Visible Γ c)
    (ρ : ∀ i, ProjectiveRight (K i) (G i) (Fin (m i) → K i))
    (g : ∀ i, G i) (r l : ∀ i, Fin (m i))

include h in
theorem normalize (one : Word Γ (fun i => vector (c i)
    ((ρ i).act 1 (Pi.single (r i) 1) (r i))))
    (atG : Word Γ (fun i => vector (c i) ((ρ i).act (g i) (Pi.single (r i) 1) (l i)))) :
    Word Γ (fun i => vector (c i) ((Ordinary.normalize (ρ i)).act (g i)
      (Pi.single (r i) 1) (l i))) := by
  have inv := BasisRAM.inverse h (fun i => (scale (ρ i))⁻¹)
    (one.congr fun i => congrArg (vector (c i)) (identity (ρ i) (r i)))
  exact (h.mul (fun i => (scale (ρ i)).val)
    (fun i => (ρ i).act (g i) (Pi.single (r i) 1) (l i))
    (inv.congr fun i => by rw [inv_inv]) atG).congr fun i =>
      congrArg (vector (c i)) (normalized (ρ i) (g i) (r i) (l i)).symm

end ColumnRows

end GI.LogSquared.FrameRAM
end
