module

public import Isomorphism.LogSquared.FrameRAM.FactorPermutation
public import Isomorphism.LogSquared.FrameRAM.FactorDimensions

@[expose] public section

/-! # Read the transported center element on the destination diagonal -/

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

theorem arrow (c : ∀ i, (plan (b i)).K (j i))
    (hc : Word Γ (fun i => vector ((plan (b i)).fieldBasis (j i)) (c i))) :
    Word Γ (fun i => vector ((plan (b i)).fieldBasis (k i)) ((hit i).arrow (c i))) := by
  let z := fun i => (plan (b i)).diagonal (j i) (c i)
  have hz := Layout.readDiagonal (Residue.algebra h) hj (fun i => plan (b i)) c hc
  have v := twist (fun i => lift (b i) (z i)) ((Residue.map h).preimage z hz)
  let r := fun i => (⟨0,Nat.pos_of_ne_zero (positive (b i) (k i)).out⟩ :
    Fin ((plan (b i)).degree (k i)))
  have hk := destination h hj H g twist hit
  apply (entry h hk r r (Num.const Γ 0) (Num.const Γ 0) _ v).congr
  intro i
  apply congrArg (vector ((plan (b i)).fieldBasis (k i)))
  dsimp only [z]
  rw [diagonal_sent (b i) (H i) (hit i),Pi.single_eq_same]
  simp

end Reduction
end Splitting

end GI.LogSquared.FrameRAM
end
