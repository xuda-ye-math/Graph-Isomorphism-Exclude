module

public import Isomorphism.LogSquared.FrameRAM.FactorOrder

@[expose] public section

/-! # Index the abstract product in exactly the computed order -/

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
variable {p n : ℕ} [Fact p.Prime] {R : Type} [Ring R] [Algebra (ZMod p) R]
    [Finite R] [IsSemisimpleRing R] (b : Basis (Fin n) (ZMod p) R)

abbrev Index := Fin (values b).length
abbrev tag (i : Index b) := ((values b).get i).val

structure Layout (b : Basis (Fin n) (ZMod p) R) where
  K : Index b → Type
  [field : ∀ i, Field (K i)]
  [alg : ∀ i, Algebra (ZMod p) (K i)]
  [finite : ∀ i, Finite (K i)]
  d : Index b → ℕ
  [positive : ∀ i, NeZero (d i)]
  chart : R ≃ₐ[ZMod p] ProductRing K d
  tags : ∀ i, chart (tag b i) = Pi.single i 1

attribute [instance] Layout.field Layout.alg Layout.finite Layout.positive

theorem layouts : Nonempty (Layout b) := by
  let _ := Module.Finite.of_basis b
  obtain ⟨m,K,d,f,a,t,h,⟨e⟩,_⟩ := finite_blocks (ZMod p) R
  let r := order e.toRingEquiv b
  let M := fun i => Matrix (Fin (d i)) (Fin (d i)) (K i)
  let v := (AlgEquiv.piCongrLeft (ZMod p) M r).symm
  refine ⟨⟨fun j => K (r j),fun j => d (r j),e.trans v,?_⟩⟩
  intro i
  funext j
  change e.toRingEquiv ((values b).get i).val (r j) = _
  rw [ordered]
  by_cases h : j = i
  · subst j
    simp only [r,Pi.single_eq_same]
  · have ne : r j ≠ order e.toRingEquiv b i := r.injective.ne h
    rw [Pi.single_eq_of_ne ne,Pi.single_eq_of_ne h]

end Splitting

end GI.LogSquared.FrameRAM
end
