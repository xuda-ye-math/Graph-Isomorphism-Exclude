module

public import Isomorphism.LogSquared.FrameRAM.FactorCenters

@[expose] public section

/-! # Center comparisons with explicit group representatives -/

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
variable {p n : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (ZMod p) A]
    [Finite A] (b : Basis (Fin n) (ZMod p) A)

attribute [local instance] finiteResidue
variable {G : Type} [Group G] {N : Subgroup G} [N.Normal] {σ : G → A ≃+* A}
    (H : Law σ N) {j k : Index (reducedBasis b)} {g : G}

def equalAt (j k : Index (reducedBasis b)) (g g' : G) : Prop :=
  Blocks.readArrow (center b H) j k (QuotientGroup.mk' N g) =
    Blocks.readArrow (center b H) j k (QuotientGroup.mk' N g')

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
    (along : ∀ (m : α → ℕ) (v : ∀ z : Σ i, Fin (m i), A z.1),
      Word (Γ.bindFin m) (fun z => vector (b z.1) (v z)) →
      Word (Γ.bindFin m) (fun z => vector (b z.1) (σ z.1 (g z.1) (v z))))
    {k : ∀ i, Index (reducedBasis (b i))}
    (hit : ∀ i, (motion (b i) (H i)).action.act (j i) (QuotientGroup.mk' (N i) (g i)) = k i)
    (g' : ∀ i, G i)
    (twist' : ∀ v : ∀ i, A i, Word Γ (fun i => vector (b i) (v i)) →
      Word Γ (fun i => vector (b i) (σ i (g' i) (v i))))
    (along' : ∀ (m : α → ℕ) (v : ∀ z : Σ i, Fin (m i), A z.1),
      Word (Γ.bindFin m) (fun z => vector (b z.1) (v z)) →
      Word (Γ.bindFin m) (fun z => vector (b z.1) (σ z.1 (g' z.1) (v z))))
    (hit' : ∀ i, (motion (b i) (H i)).action.act (j i) (QuotientGroup.mk' (N i) (g' i)) = k i)
include hj twist along hit twist' along' hit'

theorem equalAtBit : Num Γ (fun i => bit (equalAt (b i) (H i) (j i) (k i) (g i) (g' i))) :=
  sameReading h hj H g twist along (k := k) (fun i => FieldAction.hit_iff.mp (hit i))
    g' twist' along' (fun i => FieldAction.hit_iff.mp (hit' i))

end Reduction
end Splitting

end GI.LogSquared.FrameRAM
end
