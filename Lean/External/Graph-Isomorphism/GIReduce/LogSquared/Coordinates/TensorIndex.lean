module

public import GITheory.LogSquared.Classical.PureList
public import GIReduce.Algebra.Finite.ExtensionRows.Tower
public import Mathlib.LinearAlgebra.TensorProduct.Basis

@[expose] public section

/-! # Row-major tensor products of displayed bases -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra GI.LogSquared.Classical.Twist.Data Module TensorProduct
namespace TensorIndex
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]
    {n : ℕ} (b : Basis (Fin n) E V)

def square : Basis (Fin (n*n)) E (V ⊗[E] V) :=
  (b.tensorProduct b).reindex finProdFinEquiv

theorem pair (i j : Fin n) :
    square b (finProdFinEquiv (i,j)) = b i ⊗ₜ[E] b j := by
  rw [square,Basis.reindex_apply,Equiv.symm_apply_apply,Basis.tensorProduct_apply]

theorem list : List.ofFn (square b) = products E (List.ofFn b) := by
  rw [List.ofFn_eq_map,ExtensionRows.pairs]
  simp only [pair,products,List.ofFn_eq_map,List.product,List.flatMap_map,List.map_flatMap,
    List.map_map,Function.comp_def]

def entry (a : V ≃ₗ[E] V) (i j : Fin n) := b.repr (a (b j)) i

theorem squareEntry (a : V ≃ₗ[E] V) (i j : Fin (n*n)) :
    entry (square b) (TensorProduct.congr a a) i j =
      entry b a (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
        entry b a (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := by
  obtain ⟨⟨u,v⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨w,x⟩,rfl⟩ := finProdFinEquiv.surjective j
  rw [entry,pair,congr_tmul,square,Basis.repr_reindex_apply,Equiv.symm_apply_apply,
    Equiv.symm_apply_apply,Basis.tensorProduct_repr_tmul_apply]
  simp [entry,mul_comm]

end TensorIndex

end GI.LogSquared.Coordinates.Native
end
