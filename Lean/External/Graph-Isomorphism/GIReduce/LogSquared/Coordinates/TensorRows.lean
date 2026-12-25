module

public import GIReduce.LogSquared.Coordinates.TensorIndex
public import GITheory.LogSquared.Classical.FourthTarget

@[expose] public section

/-! # Recover the order of arbitrary lists of fourth powers -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra GI.LogSquared.Classical.Twist.Data Module TensorProduct
namespace TensorIndex
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V] {n : ℕ}

def twice {W : Type} [AddCommGroup W] (E : Type) [Field E] [Module E W]
    (v : Fin n → W) (i : Fin (n*n)) : W ⊗[E] W :=
  v (finProdFinEquiv.symm i).1 ⊗ₜ[E] v (finProdFinEquiv.symm i).2

theorem twice_pair (v : Fin n → V) (i j : Fin n) :
    twice E v (finProdFinEquiv (i,j)) = v i ⊗ₜ[E] v j := by
  rw [twice,Equiv.symm_apply_apply]

theorem twice_list (v : Fin n → V) :
    List.ofFn (twice E v) = products E (List.ofFn v) := by
  rw [List.ofFn_eq_map,ExtensionRows.pairs]
  simp only [twice_pair,products,List.ofFn_eq_map,List.product,List.flatMap_map,List.map_flatMap,
    List.map_map,Function.comp_def]

theorem ordered (s : List (Dual E V)) :
    List.ofFn (twice E (twice E s.get)) = dualProducts s := by
  rw [twice_list,twice_list,List.ofFn_get,dualProducts]

end TensorIndex
end GI.LogSquared.Coordinates.Native
end
