module

public import Isomorphism.LogSquared.FrameRAM.FactorRead
public import Mathlib.Algebra.Central.End

@[expose] public section

/-! # Recover the coefficient field of a central algebra in the computed center basis -/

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
variable {p n : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (ZMod p) A] [Nontrivial A]
    (K : Type) [Field K] [Algebra (ZMod p) K] [Algebra K A]
    [IsScalarTower (ZMod p) K A] [Algebra.IsCentral K A]
    (b : Basis (Fin n) (ZMod p) A)

def equiv (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] [Algebra (ZMod p) A]
    [IsScalarTower (ZMod p) K A] : K ≃ₐ[ZMod p] Subalgebra.center (ZMod p) A := by
  let f := IsScalarTower.toAlgHom (ZMod p) K A
  let g := f.codRestrict (Subalgebra.center (ZMod p) A) fun x =>
    Subalgebra.mem_center_iff.mpr fun y => (Algebra.commutes x y).symm
  refine AlgEquiv.ofBijective g ⟨g.injective,?_⟩
  intro x
  have hx : x.val ∈ Subalgebra.center K A :=
    Subalgebra.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp x.property)
  rw [Algebra.IsCentral.center_eq_bot,Algebra.mem_bot] at hx
  obtain ⟨y,hy⟩ := hx
  exact ⟨y,Subtype.ext hy⟩

abbrev basis := (Center.basis b).map (equiv (A := A) K p).symm.toLinearEquiv

theorem columns_eq :
    columns (basis K b) b (IsScalarTower.toAlgHom (ZMod p) K A) =
      columns (Center.basis b) b (Subalgebra.center (ZMod p) A).val := by
  rw [BasisRAM.columns_eq,BasisRAM.columns_eq]
  apply congrArg (matrix b)
  apply List.map_congr_left
  intro j _
  exact congrArg (fun x : Subalgebra.center (ZMod p) A => x.val)
    ((equiv (A := A) K p).apply_symm_apply (Center.basis b j))

end Scalars
end Splitting

end GI.LogSquared.FrameRAM
end
