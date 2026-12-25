module

public import Isomorphism.LogSquared.FrameRAM.FactorMap

@[expose] public section

/-! # Order the basis in the ambient algebra before returning to a simple summand -/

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

structure Factor {p : ℕ} [Fact p.Prime] (R S : Type) [Ring R] [Ring S]
    [Algebra (ZMod p) R] [Algebra (ZMod p) S] where
  get : R →ₐ[ZMod p] S
  put : S →ₗ[ZMod p] R
  back : Function.LeftInverse get put

namespace Factor
variable {p n : ℕ} [Fact p.Prime] {R S : Type} [Ring R] [Ring S]
    [Algebra (ZMod p) R] [Algebra (ZMod p) S]
    (f : Factor (p := p) R S) (b : Basis (Fin n) (ZMod p) R)

abbrev endomorphism := f.put.comp f.get.toLinearMap
abbrev rows := (axes b).gens.map f.endomorphism

theorem spans : rowSpan (ZMod p) (f.rows b) = LinearMap.range f.put := by
  rw [rows,row_span_map,(axes b).spans,Submodule.map_top,endomorphism,
    LinearMap.range_comp,LinearMap.range_eq_top.mpr (show Function.Surjective f.get.toLinearMap from
      f.back.surjective),Submodule.map_top]

abbrev partialBasis := explicitBasis b (LinearMap.range f.put) (f.rows b) (f.spans b)
abbrev identify := LinearEquiv.ofInjective f.put f.back.injective
abbrev basis := (f.partialBasis b).2.map f.identify.symm

theorem columns_eq : columns (f.basis b) b f.put =
    columns (f.partialBasis b).2 b (LinearMap.range f.put).subtype := by
  rw [BasisRAM.columns_eq,BasisRAM.columns_eq]
  apply congrArg (matrix b)
  apply List.map_congr_left
  intro i _
  rw [basis,Basis.map_apply]
  exact congrArg Subtype.val (f.identify.apply_symm_apply ((f.partialBasis b).2 i))

end Factor
end Splitting

end GI.LogSquared.FrameRAM
end
