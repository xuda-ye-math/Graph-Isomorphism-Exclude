module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Interchange

@[expose] public section

/-!
# The individual endomorphism algebras of an indexed tensor product

An endomorphism in one coordinate extends by the identity outside it.
The resulting subalgebras commute for distinct indices.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose

open Module PiTensorProduct
open scoped TensorProduct

variable {X : Type} [DecidableEq X] (F : Type) [Field F] (V : X → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]

def atSlot (i : X) (A : End F (V i)) : ∀ j, End F (V j) :=
  Function.update (fun j => (1 : End F (V j))) i A

theorem atSlot_one (i : X) :
    PiTensorProduct.map (atSlot F V i 1) = 1 := by
  rw [atSlot, Function.update_eq_self, PiTensorProduct.map_one]

def slot (i : X) : End F (V i) →ₐ[F] End F (⨂[F] j, V j) where
  toFun A := PiTensorProduct.map (atSlot F V i A)
  map_zero' := by
    have he := PiTensorProduct.map_update_smul (fun j => (1 : End F (V j))) i
      (0 : F) (1 : End F (V i))
    rw [zero_smul,zero_smul] at he
    exact he
  map_one' := atSlot_one F V i
  map_add' A B := PiTensorProduct.map_update_add _ i A B
  map_mul' A B := by
    rw [← PiTensorProduct.map_mul]
    congr 1
    funext j
    by_cases h : j = i
    · subst j
      simp only [atSlot,Function.update_self]
    simp only [atSlot,Function.update_of_ne h,one_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,atSlot,
      PiTensorProduct.map_update_smul,Function.update_eq_self,PiTensorProduct.map_one]

theorem slot_pure (i : X) (A : End F (V i)) (v : ∀ j, V j) :
    slot F V i A (tprod F v) = tprod F (Function.update v i (A (v i))) := by
  change PiTensorProduct.map (atSlot F V i A) _ = _
  rw [map_tprod]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp only [atSlot,Function.update_self]
  simp only [atSlot,Function.update_of_ne h,one_apply_eq_self]

theorem slot_commute {i j : X} (h : i ≠ j) (A : End F (V i)) (B : End F (V j)) :
    Commute (slot F V i A) (slot F V j B) := by
  change PiTensorProduct.map (atSlot F V i A) * PiTensorProduct.map (atSlot F V j B) =
    PiTensorProduct.map (atSlot F V j B) * PiTensorProduct.map (atSlot F V i A)
  rw [← PiTensorProduct.map_mul,← PiTensorProduct.map_mul]
  congr 1
  funext k
  by_cases hk : k = i
  · subst k
    simp only [atSlot,Function.update_of_ne h,one_mul,mul_one]
  simp only [atSlot,Function.update_of_ne hk,one_mul,mul_one]

end GI.Vector.Coordinates.Decompose
