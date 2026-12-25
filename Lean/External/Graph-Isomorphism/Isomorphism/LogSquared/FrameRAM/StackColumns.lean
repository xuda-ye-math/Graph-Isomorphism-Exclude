module

public import Isomorphism.LogSquared.FrameRAM.ColumnLocal
public import Isomorphism.LogSquared.FrameRAM.ColumnMatch

@[expose] public section

/-! # Column-major storage for a cyclic comparison over the local field -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.LogSquared.Wide.Wire.CoordinatePlay
open scoped GI.LogSquared.Positions.Mixed.Stack
namespace Stacks
variable {K : Type} [Field K] {n r : ℕ}

abbrev Space (K : Type) [Field K] (n r : ℕ) := Stack.Rows K (Fin n → K) r
abbrev basis (K : Type) [Field K] (n r : ℕ) := Stack.rowBasis (Pi.basisFun K (Fin n)) r

abbrev entry (x : Space K n r) (j : Fin r) (l : Fin n) := x (Pi.single j 1) l

theorem coordinate (x : Space K n r) (j : Fin r) (l : Fin n) :
    (basis K n r).repr x (finProdFinEquiv (j,l)) = entry x j l := by
  simp [basis,Stack.rowBasis,entry]
  change LinearMap.toMatrix (Pi.basisFun K (Fin r)) (Pi.basisFun K (Fin n)) x l j = _
  rw [LinearMap.toMatrix_apply,Pi.basisFun_apply]
  rfl

theorem address (x : Space K n r) (i : Fin (r*n)) :
    entry x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 = (basis K n r).repr x i := by
  rw [← coordinate,Prod.mk.eta,Equiv.apply_symm_apply]

theorem column (t : Fin (r*n)) (j : Fin r) :
    basis K n r t (Pi.single j 1) =
      if (finProdFinEquiv.symm t).1 = j then Pi.single (finProdFinEquiv.symm t).2 1 else 0 := by
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective t
  have h := Basis.linearMap_apply_apply (Pi.basisFun K (Fin r)) (Pi.basisFun K (Fin n)) (b,a) j
  simpa [basis,Stack.rowBasis] using h

theorem frame {U : Submodule K (Fin n → K)} (b : Basis (Fin r) K U) (j : Fin r) (l : Fin n) :
    entry (Stack.frame b) j l = (b j).val l := by
  change (b.equivFun.symm (Pi.single j 1)).val l = _
  rw [Basis.equivFun_symm_single]

end Stacks

end GI.LogSquared.FrameRAM
end
