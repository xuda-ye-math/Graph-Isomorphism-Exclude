module

public import Isomorphism.LogSquared.FrameRAM.FactorCertificates

@[expose] public section

/-! # Prime basis interfaces for products of fields and norm preimages -/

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

namespace Certificates
variable {p n : α → ℕ} [∀ i, Fact (p i).Prime]

theorem split {A : α → Type} [∀ i, CommRing (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Finite (A i)] [∀ i, IsReduced (A i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)} (h : Nonunit.Visible Γ b) :
    ∃ l : ∀ i, List (A i), Word Γ (fun i => matrix (b i) (l i)) ∧
      ∀ i, (l i).Nodup ∧ ∀ z, z ∈ l i ↔ IsLabel z :=
  ⟨fun i => Solvable.projections (axes (b i)),h.projections,
    fun i => ⟨Solvable.projections_nodup (axes (b i)),Solvable.projections_exact _⟩⟩

theorem norm {K L : α → Type} [∀ i, Field (K i)] [∀ i, Field (L i)] [∀ i, Algebra (K i) (L i)]
    [∀ i, DecidableEq (L i)] [∀ i, Finite (K i)] [∀ i, Finite (L i)]
    [∀ i, Algebra (ZMod (p i)) (L i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (L i)} (h : Nonunit.Visible Γ b)
    (degree : Num Γ (fun i => finrank (K i) (L i)))
    (base : Num Γ (fun i => finrank (ZMod (p i)) (K i))) (v : ∀ i, (K i)ˣ)
    (hv : Word Γ (fun i => vector (b i) (includeUnits (K i) (L i) (v i) : L i))) :
    ∃ z : ∀ i, (L i)ˣ, Word Γ (fun i => vector (b i) (z i).val) ∧
      ∀ i, Algebra.norm (K i) (z i).val = (v i).val :=
  ⟨_,Nonunit.normPreimage_of_roots Nonunit.binomialRoots h v hv degree base,
    fun i => normPreimage_degrees (b i) (v i)⟩

end Certificates
end Splitting

end GI.LogSquared.FrameRAM
end
