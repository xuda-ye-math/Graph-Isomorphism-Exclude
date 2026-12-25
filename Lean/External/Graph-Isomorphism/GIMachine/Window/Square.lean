module

public import GIMachine.Window.Table
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Diagonal indexing in a permutation square

An equal pair acts on the diagonal by the original permutation.
The diagonal labels have constant stride, which lets the projection
read the original row without searching for a word in the group.
-/

namespace GI.RAM.Window

variable {n : ℕ}

def squarePair (n : ℕ) : Table n →* Equiv.Perm (Fin n × Fin n) where
  toFun p := Equiv.prodCongr p p
  map_one' := rfl
  map_mul' _ _ := rfl

def square (n : ℕ) : Table n →* Table (n*n) :=
  finProdFinEquiv.permCongrHom.toMonoidHom.comp (squarePair n)

def corner (i : Fin n) := finProdFinEquiv (i,i)

theorem corner_val (i : Fin n) : (corner i).val = (n+1)*i.val := by
  change i.val + n*i.val = _
  ring

theorem corner_injective : Function.Injective (@corner n) :=
  fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).1

theorem square_apply (p : Table n) (i : Fin n) :
    square n p (corner i) = corner (p i) := by
  change (finProdFinEquiv.permCongr (Equiv.prodCongr p p)) (finProdFinEquiv (i,i)) = _
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
  rfl

theorem square_injective (n : ℕ) : Function.Injective (square n) := by
  intro p q hp
  ext i
  have h := congrArg (fun u : Table (n*n) => u (corner i)) hp
  simp only [square_apply] at h
  exact congrArg Fin.val (corner_injective h)

end GI.RAM.Window
