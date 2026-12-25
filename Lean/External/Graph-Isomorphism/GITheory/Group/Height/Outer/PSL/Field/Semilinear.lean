module

public import GITheory.Group.Height.Outer.PSL.Field.Coordinates
public import Mathlib.Algebra.Ring.Aut

@[expose] public section

/-!
# A common field automorphism on every root

Dividing by the image of one removes the scalar on each root. The
commutator relation then forces equality along every row and column.
A spare index connects any two directed edges, including opposite ones.
-/

noncomputable section

namespace GI.Height.OuterBudget.Projective

variable {n : ℕ} {F : Type*} [Field F] [Finite F] {i j k l : Fin (n+3)}

theorem spare (i j : Fin (n+3)) : ∃ k, i ≠ k ∧ j ≠ k := by
  by_contra! h
  have ht : (Finset.univ : Finset (Fin (n+3))) ⊆ {i,j} := by
    intro k _
    by_cases hi : i = k
    · simp [hi]
    · simp [h k hi]
  have hc := (Finset.card_le_card ht).trans (Finset.card_insert_le i {j})
  simp at hc

def ratio (e : stabilizer n F) (hij : i ≠ j) (x : F) : F :=
  coord e hij x / coord e hij 1

theorem scale_product (e : stabilizer n F) (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) :
    coord e hij 1 = coord e hik 1 * coord e hkj 1 := by
  simpa using coord_product e hik hkj hij 1 1

theorem ratio_product (e : stabilizer n F) (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j)
    (x y : F) : ratio e hij (x*y) = ratio e hik x * ratio e hkj y := by
  unfold ratio
  rw [coord_product e hik hkj hij, scale_product e hik hkj hij,div_mul_div_comm]

@[simp] theorem ratio_one (e : stabilizer n F) (hij : i ≠ j) : ratio e hij 1 = 1 :=
  div_self (coord_one_ne e hij)

theorem ratio_row (e : stabilizer n F) (hij : i ≠ j) (hik : i ≠ k) (x : F) :
    ratio e hij x = ratio e hik x := by
  by_cases hkj : k = j
  · subst k
    rfl
  simpa using ratio_product e hik hkj hij x 1

theorem ratio_col (e : stabilizer n F) (hij : i ≠ j) (hkj : k ≠ j) (x : F) :
    ratio e hij x = ratio e hkj x := by
  by_cases hik : i = k
  · subst k
    rfl
  simpa using ratio_product e hik hkj hij 1 x

theorem ratio_unique (e : stabilizer n F) (hij : i ≠ j) (hkl : k ≠ l) (x : F) :
    ratio e hij x = ratio e hkl x := by
  obtain ⟨m,him,hkm⟩ := spare i k
  exact (ratio_row e hij him x).trans ((ratio_col e him hkm x).trans (ratio_row e hkm hkl x))

theorem ratio_mul (e : stabilizer n F) (hij : i ≠ j) (x y : F) :
    ratio e hij (x*y) = ratio e hij x * ratio e hij y := by
  obtain ⟨k,hik,hjk⟩ := spare i j
  rw [ratio_product e hik hjk.symm hij,ratio_row e hik hij,ratio_col e hjk.symm hij]

def normalized (e : stabilizer n F) : RingAut F :=
  let h := Fin.succ_ne_zero (0 : Fin (n+2))
  have hi : Function.Injective (ratio e h) := fun _ _ hxy =>
    (coord e h).injective ((div_left_inj₀ (coord_one_ne e h)).mp hxy)
  { toEquiv := Equiv.ofBijective (ratio e h) ⟨hi,Finite.surjective_of_injective hi⟩
    map_add' := by
      intro x y
      change ratio e h (x+y) = ratio e h x + ratio e h y
      unfold ratio
      rw [map_add,add_div]
    map_mul' := ratio_mul e h }

theorem coord_normalized (e : stabilizer n F) (hij : i ≠ j) (x : F) :
    coord e hij x = normalized e x * coord e hij 1 := by
  have h : normalized e x = ratio e hij x :=
    ratio_unique e (Fin.succ_ne_zero (0 : Fin (n+2))) hij x
  rw [h,ratio,div_mul_cancel₀ _ (coord_one_ne e hij)]

theorem normalized_product (e f : stabilizer n F) :
    normalized (e*f) = normalized e * normalized f := by
  ext x
  let h := Fin.succ_ne_zero (0 : Fin (n+2))
  apply mul_right_cancel₀ (coord_one_ne (e*f) h)
  rw [← coord_normalized,coord_mul,coord_mul,RingAut.mul_apply]
  rw [coord_normalized f h x,coord_normalized e h (normalized f x * coord f h 1),
    coord_normalized e h (coord f h 1),map_mul,mul_assoc]

def fieldMap (n : ℕ) (F : Type*) [Field F] [Finite F] : stabilizer n F →* RingAut F :=
  MonoidHom.mk' normalized normalized_product

end GI.Height.OuterBudget.Projective
