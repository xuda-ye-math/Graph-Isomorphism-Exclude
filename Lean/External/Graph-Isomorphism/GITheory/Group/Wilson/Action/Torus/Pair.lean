module

public import GITheory.Group.Wilson.Action.Torus.Determinant

@[expose] public section

/-!
# Independent scaling on every pair of positive root groups

Two distinct positive characters determine both torus parameters.
Over a finite field they give every ordered pair of multipliers,
including pairs in which one multiplier is fixed at one.
-/

namespace GI.Wilson

open Exponent

variable {F : Type*} [Field F] {τ : F ≃+* F}

theorem charAt_pair_injective (hτ : Twist τ) (i j : Fin 16)
    (hi : i.val < 8) (hj : j.val < 8) (hne : i ≠ j) :
    Function.Injective (fun t : Fˣ × Fˣ =>
      (charAt τ i t.1 t.2,charAt τ j t.1 t.2)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  have hm (r : Fin 16) (hr : charAt τ r a b = charAt τ r c d) :
      value τ (row r) (a/c) (b/d) = 1 := by
    rw [value_div,← charAt_eq hτ,← charAt_eq hτ,div_eq_one]
    exact hr
  have hu := hm i (congrArg Prod.fst he)
  have hv := hm j (congrArg Prod.snd he)
  have hd := norm_det_dvd i j hi hj hne
  exact Prod.ext (div_eq_one.mp (eq_one_of_norm hτ hd (det_fst hτ hu hv)))
    (div_eq_one.mp (eq_one_of_norm hτ hd (det_snd hτ hu hv)))

theorem charAt_pair [Finite F] (hτ : Twist τ) (i j : Fin 16)
    (hi : i.val < 8) (hj : j.val < 8) (hne : i ≠ j) (u v : Fˣ) :
    ∃ a b, charAt τ i a b = u ∧ charAt τ j a b = v := by
  obtain ⟨⟨a,b⟩,h⟩ := Finite.surjective_of_injective
    (charAt_pair_injective hτ i j hi hj hne) (u,v)
  exact ⟨a,b,congrArg Prod.fst h,congrArg Prod.snd h⟩

end GI.Wilson
