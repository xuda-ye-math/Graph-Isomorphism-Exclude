module

public import Isomorphism.LogSquared.FrameRAM.FactorColumns

@[expose] public section

/-! # Recover all columns of each prime-linear field arrow -/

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
    (along : ∀ (m : α → ℕ) (v : ∀ z : Σ i, Fin (m i), A z.1),
      Word (Γ.bindFin m) (fun z => vector (b z.1) (v z)) →
      Word (Γ.bindFin m) (fun z => vector (b z.1) (σ z.1 (g z.1) (v z))))
    {k : ∀ i, Index (reducedBasis (b i))}
    (hit : ∀ i, (motion (b i) (H i)).Hits (j i) (k i) (QuotientGroup.mk' (N i) (g i)))
include hj twist along hit

theorem linear :
    Map Γ (fun i => (plan (b i)).fieldBasis (j i))
      (fun i => (plan (b i)).fieldBasis (k i))
      (fun i => ((hit i).prime (p i)).toLinearMap) := by
  have hk := destination h hj H g twist hit
  have d := fields h hj
  have e := fields h hk
  refine mapFromValues ⟨d.prime,d.size⟩ ⟨e.prime,e.size⟩
    (fun i => (hit i).prime (p i)) ?_
  intro m y hy
  exact arrow (h.liftFin m) (j := fun z => j z.1) (hj.liftFin m)
    (fun z => H z.1) (fun z => g z.1) (along m) (k := fun z => k z.1)
    (fun z => hit z.1) y hy

end Reduction
end Splitting

end GI.LogSquared.FrameRAM
end
