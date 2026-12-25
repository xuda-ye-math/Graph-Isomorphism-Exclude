module

public import Isomorphism.LogSquared.FrameRAM.FactorMotion
public import Isomorphism.LogSquared.FrameRAM.FactorLocate

@[expose] public section

/-! # Recover each image index by lifting, moving and projecting its central label -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.Auxiliary.SingleExponential.Operators.LabelOrder
open GI.Auxiliary.Residue
open Blocks.Motion
namespace Splitting

namespace Reduction
attribute [local instance] finiteResidue
variable {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {A : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)] [∀ i, Finite (A i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)}
    (h : Nonunit.Visible Γ b) {j : ∀ i, Index (reducedBasis (b i))} (hj : Num Γ (fun i => (j i).val))
include h

variable {G : α → Type} [∀ i, Group (G i)] {N : ∀ i, Subgroup (G i)} [∀ i, (N i).Normal]
    {σ : ∀ i, G i → A i ≃+* A i} (H : ∀ i, Law (σ i) (N i))
    (g : ∀ i, G i)
    (twist : ∀ v : ∀ i, A i, Word Γ (fun i => vector (b i) (v i)) →
      Word Γ (fun i => vector (b i) (σ i (g i) (v i))))
    {k : ∀ i, Index (reducedBasis (b i))}
    (hit : ∀ i, (motion (b i) (H i)).Hits (j i) (k i) (QuotientGroup.mk' (N i) (g i)))
include hj twist hit

theorem destination : Num Γ (fun i => (k i).val) := by
  let z := fun i => tag (reducedBasis (b i)) (j i)
  have r := Residue.map h
  have v := twist (fun i => lift (b i) (z i)) (r.preimage z (readTag (Residue.algebra h) hj))
  apply indexOfTag (Residue.algebra h)
  exact (r.apply _ v).congr fun i =>
    congrArg (vector (reducedBasis (b i))) (tag_sent (b i) (H i) (hit i))

omit hit in
theorem permutation : Num Γ (fun i =>
    ((motion (b i) (H i)).action.act (j i) (QuotientGroup.mk' (N i) (g i))).val) :=
  destination h hj H g twist (fun _ => FieldAction.hit_iff.mp rfl)

end Reduction
end Splitting

end GI.LogSquared.FrameRAM
end
