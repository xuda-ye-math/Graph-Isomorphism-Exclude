module

public import Isomorphism.LogSquared.FrameRAM.FactorArrow

@[expose] public section

/-! # Package the center calculation without choosing coordinates on a new field -/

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

def Sends (Γ : Formula.Context α)
    {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {A : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)] [∀ i, Finite (A i)]
    (b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i))
    {G : α → Type} [∀ i, Group (G i)] {N : ∀ i, Subgroup (G i)} [∀ i, (N i).Normal]
    {σ : ∀ i, G i → A i ≃+* A i} (H : ∀ i, Law (σ i) (N i)) (g : ∀ i, G i)
    (j : ∀ i, Index (reducedBasis (b i))) : Prop :=
  ∀ (k : ∀ i, Index (reducedBasis (b i)))
    (hit : ∀ i, (motion (b i) (H i)).Hits (j i) (k i) (QuotientGroup.mk' (N i) (g i)))
    (c : ∀ i, (plan (b i)).K (j i)), Word Γ (fun i =>
      vector ((plan (b i)).fieldBasis (j i)) (c i)) →
    Word Γ (fun i => vector ((plan (b i)).fieldBasis (k i)) ((hit i).arrow (c i)))

end Reduction
end Splitting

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

include hj twist in
theorem sends : Sends Γ b H g j :=
  fun k hit => arrow h hj H g twist (k := k) hit

end Reduction
end Splitting

end GI.LogSquared.FrameRAM
end
