module

public import Isomorphism.LogSquared.FrameRAM.FactorBasis

@[expose] public section

/-! # Use only the projector matrix to read a summand and its multiplication -/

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

namespace Factor
variable {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {R S : α → Type} [∀ i, Ring (R i)] [∀ i, Ring (S i)]
    [∀ i, Algebra (ZMod (p i)) (R i)] [∀ i, Algebra (ZMod (p i)) (S i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (R i)}
    (f : ∀ i, Factor (p := p i) (R i) (S i))
    (m : Map Γ b b (fun i => (f i).endomorphism))
include m

theorem injection : Map Γ (fun i => (f i).basis (b i)) b (fun i => (f i).put) := by
  have a := m.source.embedded (fun i => LinearMap.range (f i).put)
    (fun i => (f i).rows (b i)) (fun i => (f i).spans (b i)) m.images
  exact ⟨⟨a.source.prime,a.source.size⟩,m.source,
    a.images.congr fun i => ((f i).columns_eq (b i)).symm⟩

theorem projection : Map Γ b (fun i => (f i).basis (b i))
    (fun i => (f i).get.toLinearMap) := by
  have a := injection f m
  refine ⟨m.source,a.source,?_⟩
  apply a.pullRows (fun i => (f i).back.injective)
    (fun i => (axes (b i)).gens.map (f i).get.toLinearMap)
  exact m.images.congr fun i => by rw [List.map_map]; rfl

theorem visible (h : Nonunit.Visible Γ b) :
    Nonunit.Visible Γ (fun i => (f i).basis (b i)) :=
  Map.quotient (fun i => (f i).get) (fun i => (f i).back.surjective) (projection f m) h

end Factor
end Splitting

end GI.LogSquared.FrameRAM
end
