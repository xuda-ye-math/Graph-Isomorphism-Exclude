module

public import Isomorphism.LogSquared.FrameRAM.FactorScan

@[expose] public section

/-! # Cut out one matrix factor by a computable linear projector -/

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

abbrev Mat := Matrix (Fin (L.d j)) (Fin (L.d j)) (L.K j)

def project : R →ₐ[ZMod p] L.Mat j :=
  (Pi.evalAlgHom (ZMod p) L.Mat j).comp L.chart.toAlgHom

def inject : L.Mat j →ₗ[ZMod p] R :=
  L.chart.symm.toLinearMap.comp (LinearMap.single (ZMod p) L.Mat j)

theorem section_eq (x : L.Mat j) : L.project j (L.inject j x) = x := by
  change L.chart (L.chart.symm (Pi.single j x)) j = x
  rw [AlgEquiv.apply_symm_apply,Pi.single_eq_same]

theorem projected (x : R) : L.inject j (L.project j x) = cut b j x := by
  apply L.chart.injective
  change L.chart (L.chart.symm (Pi.single j (L.chart x j))) = L.chart (tag b j * x)
  rw [AlgEquiv.apply_symm_apply,map_mul,L.tags]
  funext i
  by_cases h : i = j
  · subst i
    simp
  · simp only [Pi.mul_apply,Pi.single_eq_of_ne h,zero_mul]

theorem injective : Function.Injective (L.inject j) :=
  Function.LeftInverse.injective (L.section_eq j)

theorem onto : Function.Surjective (L.project j) := fun x => ⟨_,L.section_eq j x⟩

end Layout
end Splitting

end GI.LogSquared.FrameRAM
end
