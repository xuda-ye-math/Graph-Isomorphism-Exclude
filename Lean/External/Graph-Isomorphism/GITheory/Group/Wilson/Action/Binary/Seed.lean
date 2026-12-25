module

public import GITheory.Group.Wilson.Action.Binary.Zero
public import GITheory.Group.Wilson.Action.Binary.Remaining

@[expose] public section

/-!
# The positive unit-parameter commutators

Each binary matrix identity is transferred to an identity on vectors
over the given field. The middle factors have strictly intermediate
indices, as the interval test requires.
-/

namespace GI.Wilson.Binary

open scoped commutatorElement

theorem checked (i j : Fin 16) (hj : j.val < 8) (h : i < j) : Check i j := by
  let a : Fin 8 := ⟨i.val,by omega⟩
  let b : Fin 8 := ⟨j.val,hj⟩
  have he : ∀ u : Fin 8, u.val < b.val → Check (lift u) (lift b) := by
    intro u hu
    fin_cases u
    · exact row_0 b hu
    · exact row_1 b hu
    · exact row_2 b hu
    · exact row_3 b hu
    · exact row_4 b hu
    · exact row_5 b hu
    · exact row_6 b hu
    simp at hu
    omega
  exact he a h

variable {F : Type*} [Field F] [CharP F 2] [Finite F] {τ : F ≃+* F} (hτ : Twist τ)

theorem word_mem (K : Subgroup (group τ)) (w : List (Fin 16))
    (h : ∀ k ∈ w, X hτ k ≤ K) : word hτ w ∈ K := by
  induction w with
  | nil => exact K.one_mem
  | cons i w ih =>
    rw [word,List.map_cons,List.prod_cons]
    exact K.mul_mem (h i List.mem_cons_self (elem_mem hτ i 1 1))
      (ih fun j hj => h j (List.mem_cons_of_mem i hj))

theorem positive_commutator (i j : Fin 16) (hj : j.val < 8) (h : i < j)
    (K : Subgroup (group τ)) (hk : ∀ k : Fin 16, i < k → k < j → X hτ k ≤ K) :
    ⁅seed hτ i,seed hτ j⁆ ∈ K := by
  have hw : seed hτ i * seed hτ j =
      word hτ (middle i.val j.val) * (seed hτ j * seed hτ i) := by
    simpa [word] using word_eq hτ (u := [i,j])
      (v := middle i.val j.val ++ [j,i]) (checked i j hj h)
  rw [commutatorElement_def,hw]
  simp only [mul_assoc,mul_inv_cancel,mul_one]
  apply word_mem
  intro k hm
  exact hk k (between i j k hm).1 (between i j k hm).2

end GI.Wilson.Binary
