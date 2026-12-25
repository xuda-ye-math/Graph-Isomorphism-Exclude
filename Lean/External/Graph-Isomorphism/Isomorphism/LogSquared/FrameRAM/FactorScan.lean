module

public import Isomorphism.LogSquared.FrameRAM.FactorLayout

@[expose] public section

/-! # Read each central projector and its right ideal without matrix coordinates -/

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
variable {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {R : α → Type} [∀ i, Ring (R i)] [∀ i, Algebra (ZMod (p i)) (R i)]
    [∀ i, Finite (R i)] [∀ i, IsSemisimpleRing (R i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (R i)}
    (h : Nonunit.Visible Γ b) {j : ∀ i, Index (b i)} (hj : Num Γ (fun i => (j i).val))

include h in
theorem size : Num Γ (fun i => (values (b i)).length) :=
  (Elimination.count (centralLabels h)).congr fun _ => List.length_map _

include h hj in
theorem readTag : Word Γ (fun i => vector (b i) (tag (b i) (j i))) :=
  (show Shown Γ b from ⟨h.prime,h.size⟩).image (l := fun i => values (b i))
    (fun _ => Subtype.val) (centralLabels h) j hj

abbrev cut {p n : ℕ} [Fact p.Prime] {R : Type} [Ring R] [Algebra (ZMod p) R]
    [Finite R] [IsSemisimpleRing R] (b : Basis (Fin n) (ZMod p) R) (j : Index b) :=
  LinearMap.mulLeft (ZMod p) (tag b j)

include h hj in
theorem cutMap : Map Γ b b (fun i => cut (b i) (j i)) := by
  have d : Shown Γ b := ⟨h.prime,h.size⟩
  refine ⟨d,d,d.collect b (fun i => cut (b i) (j i)) ?_⟩
  exact (h.liftFin n).mul (fun z => tag (b z.1) (j z.1)) (fun z => b z.1 z.2)
    ((readTag h hj).liftFin n) ((d.liftFin n).entry Sigma.snd (Num.finIndex Γ n))

end Splitting

end GI.LogSquared.FrameRAM
end
