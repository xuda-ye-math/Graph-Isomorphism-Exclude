module

public import Isomorphism.LogSquared.FrameRAM.FactorCenter

@[expose] public section

/-! # Compute the central scalar action by multiplication in the displayed algebra -/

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

namespace Scalars
variable {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {A : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)] [∀ i, Nontrivial (A i)]
    (K : α → Type) [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)] [∀ i, Algebra (K i) (A i)]
    [∀ i, IsScalarTower (ZMod (p i)) (K i) (A i)] [∀ i, Algebra.IsCentral (K i) (A i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)} (h : Nonunit.Visible Γ b)
include h

theorem embed : Map Γ (fun i => basis (K i) (b i)) b
    (fun i => (IsScalarTower.toAlgHom (ZMod (p i)) (K i) (A i)).toLinearMap) := by
  have m := BasisRAM.centerMap h
  exact ⟨⟨h.prime,m.source.size⟩,m.target,m.images.congr fun i => (columns_eq (K i) (b i)).symm⟩

theorem visible : Nonunit.Visible Γ (fun i => basis (K i) (b i)) :=
  BasisRAM.restricted h (fun i => IsScalarTower.toAlgHom (ZMod (p i)) (K i) (A i))
    (fun i => (IsScalarTower.toAlgHom (ZMod (p i)) (K i) (A i)).injective) (embed K h)

theorem space : ScalarSpace Γ (fun i => basis (K i) (b i)) (fun i => axes (b i)) := by
  refine ⟨visible K h,h.width,?_⟩
  intro β Δ e inc c v hc hv
  have z := ((embed K h).weaken inc).apply c hc
  exact ((h.weaken inc).mul (fun i => algebraMap (K (e i)) (A (e i)) (c i)) v z hv).congr
    fun i => congrArg (vector (b (e i))) (Algebra.smul_def (c i) (v i)).symm

end Scalars
end Splitting

end GI.LogSquared.FrameRAM
end
