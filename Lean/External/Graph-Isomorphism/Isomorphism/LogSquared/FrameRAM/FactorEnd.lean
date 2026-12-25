module

public import Isomorphism.LogSquared.FrameRAM.FactorNatural

@[expose] public section

/-! # Read the endomorphism algebra of a single simple summand in the computed ambient order -/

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
namespace Layout
variable {p n : ℕ} [Fact p.Prime] {R : Type} [Ring R] [Algebra (ZMod p) R]
    [Finite R] [IsSemisimpleRing R] {b : Basis (Fin n) (ZMod p) R}
    (L : Layout b) (j : Index b)

abbrev Space := Fin (L.d j) → L.K j
abbrev Ops := End (L.K j) (L.Space j)

abbrev linear : L.Mat j ≃ₐ[L.K j] L.Ops j := Matrix.toLinAlgEquiv'
abbrev conversion : L.Mat j ≃ₐ[ZMod p] L.Ops j :=
  (L.linear j).restrictScalars (ZMod p)

def factor : Factor (p := p) R (L.Ops j) where
  get := (L.conversion j).toAlgHom.comp (L.project j)
  put := (L.inject j).comp (L.conversion j).symm.toLinearMap
  back x := by
    change L.conversion j (L.project j (L.inject j ((L.conversion j).symm x))) = x
    rw [L.section_eq,AlgEquiv.apply_symm_apply]

theorem end_eq : (L.factor j).endomorphism = cut b j := by
  apply LinearMap.ext
  intro x
  change L.inject j ((L.conversion j).symm (L.conversion j (L.project j x))) = _
  rw [AlgEquiv.symm_apply_apply,L.projected]

abbrev basis := (L.factor j).basis b
abbrev fieldBasis := Scalars.basis (L.K j) (L.basis j)
abbrev degree := finrank (L.K j) (L.Space j)
abbrev normalize := (L.linear j).trans (Natural.display (L.basis j))

end Layout
end Splitting

end GI.LogSquared.FrameRAM
end
