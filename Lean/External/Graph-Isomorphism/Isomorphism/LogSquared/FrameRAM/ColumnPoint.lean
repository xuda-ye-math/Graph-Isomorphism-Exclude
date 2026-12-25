module

public import Isomorphism.LogSquared.FrameRAM.ColumnEntry

@[expose] public section

/-! # Insert the ordered field basis into the band without a change of numbering -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM GI.RAM.Quartic.Elimination
namespace Multiplicity

variable {p n k : α → ℕ} [∀ i, Fact (p i).Prime]
    {Z C : α → Type} [∀ i, AddCommGroup (Z i)] [∀ i, AddCommGroup (C i)]
    [∀ i, Module (ZMod (p i)) (Z i)] [∀ i, Module (ZMod (p i)) (C i)]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    [∀ i, Module (K i) (C i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (C i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (Z i)}
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {s : ∀ i, Summand (p i) (Z i) (C i)}

namespace Visible
variable (h : Visible Γ b c s) (r : ∀ i, Fin (finrank (K i) (C i)))
    (hr : Num Γ (fun i => (r i).val))
include h hr

theorem point : Word Γ (fun i =>
    vector (b i) ((s i).push ((s i).ordered (b i) (K i) (r i)))) := by
  let xs := fun i => (Coordinates.fromBasis ((s i).ordered (b i) (K i))).gens.map (s i).push
  have v : Word Γ (fun i => matrix (b i) (xs i)) :=
    h.coordinates.vectors.congr fun i => (s i).measuredList _ _
  let l : ∀ i, Fin (xs i).length := fun i => ⟨(r i).val,by
    simp [xs,Coordinates.fromBasis]⟩
  apply (h.ambient.get v l hr).congr
  intro i
  simp [xs,l,Coordinates.fromBasis]

end Visible
end Multiplicity

end GI.LogSquared.FrameRAM
end
