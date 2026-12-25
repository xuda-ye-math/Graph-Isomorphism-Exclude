module

public import Isomorphism.LogSquared.FrameRAM.AdjustDiagonal

@[expose] public section

/-! # Scan a projected matrix in its transposed order -/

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

include hj

theorem gridTest (x : ∀ i, A i) (hx : Word Γ (fun i => vector (b i) (x i))) :
    let m := fun i => (plan (b i)).degree (j i)
    Num ((Γ.bindFin m).bindFin (fun z => m z.1)) (fun z => bit (project (plan (b z.1.1)).grid
      (x z.1.1) (j z.1.1) z.1.2 z.2 = 0)) := by
  intro m
  let l := fun z : Σ i, Fin (m i) => m z.1
  let ρ := fun z : Σ a, Fin (l a) => z.1.1
  have h' := (h.liftFin m).liftFin l
  have j' := (hj.liftFin m).liftFin l
  exact cellZero (b := fun z => b (ρ z)) h' (j := fun z => j (ρ z)) j'
    (fun z => z.1.2) Sigma.snd ((Num.finIndex Γ m).liftFin l) (Num.finIndex _ l)
    (fun z => x (ρ z)) ((hx.liftFin m).liftFin l)

end Reduction
end Splitting

end GI.LogSquared.FrameRAM
end
