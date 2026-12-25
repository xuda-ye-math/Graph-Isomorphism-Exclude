module

public import GIReduce.LogSquared.Coordinates.TensorRows

@[expose] public section

/-! # Entries of the four-fold evaluation matrix -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra GI.LogSquared.Classical.Twist.Data Module TensorProduct
namespace TensorIndex
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V] {n : ℕ}

variable {m : ℕ}

def doubled (t : Fin m → Fin n → E) (i : Fin (m*m)) (j : Fin (n*n)) :=
  t (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
    t (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2

theorem doubled_pair (t : Fin m → Fin n → E) (r s : Fin m) (x y : Fin n) :
    doubled t (finProdFinEquiv (r,s)) (finProdFinEquiv (x,y)) = t r x * t s y := by
  rw [doubled,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

variable [FiniteDimensional E V]

theorem paired (b : Basis (Fin n) E V) (v : Fin m → Dual E V)
    (r : Fin ((m*m)*(m*m))) (s : Fin ((n*n)*(n*n))) :
    pairing E V (twice E (twice E v) r) (square (square b) s) =
      doubled (doubled (fun i j => v i (b j))) r s := by
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨k,l⟩,rfl⟩ := finProdFinEquiv.surjective s
  obtain ⟨⟨a,c⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨d,e⟩,rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨w,x⟩,rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨⟨y,z⟩,rfl⟩ := finProdFinEquiv.surjective l
  simp only [twice_pair,pair,doubled_pair,pairing_apply]

end TensorIndex
end GI.LogSquared.Coordinates.Native
end
