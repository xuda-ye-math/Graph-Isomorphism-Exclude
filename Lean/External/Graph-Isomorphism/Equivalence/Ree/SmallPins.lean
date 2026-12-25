module

public import Equivalence.Ree.Words

@[expose] public section

/-!
# The G2 pins in the fixed positive root group

The defining formulas are evaluated at the certified witness indices,
including the order of the letters in each conjugation.
-/

noncomputable section

namespace GI.Equivalence.Ree

open _root_.CFSG.Blueprint.Chevalley _root_.CFSG.LieType.Chevalley
open _root_.CFSG.LieType.Ree _root_.CFSG.LieType.Ree.ReeTag

namespace Small

variable {K : Type} [Field K]

theorem pin0 (a : K) :
    smallReeX K 0 a = (xElement (τ := .G2) (1 : Fin 2) a).val := by
  have he : smallReeRoot 0 = Pi.single (1 : Fin 2) 1 := by
    funext j
    fin_cases j <;> rfl
  erw [smallReeX, he, pinnedX_single]
  rfl

theorem pin1 (a : K) :
    smallReeX K 1 a = (xElement (τ := .G2) (0 : Fin 2) a).val := by
  have he : smallReeRoot 1 = Pi.single (0 : Fin 2) 1 := by
    funext j
    fin_cases j <;> rfl
  erw [smallReeX, he, pinnedX_single]
  rfl

theorem pin2 (a : K) :
    smallReeX K 2 a =
      (weylElement .G2 K (0 : Fin 2) * xElement (τ := .G2) (1 : Fin 2) a *
        (weylElement .G2 K (0 : Fin 2))⁻¹).val := by
  have he : pinnedData .G2 (smallReeRoot 2) = (⟨1, by decide⟩, [0], 1) := by
    apply pin_test <;> decide
  rw [smallReeX, pin_word _ _ _ he]
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.prod_cons, List.prod_nil, mul_one]
  rfl

theorem pin3 (a : K) :
    smallReeX K 3 a =
      ((weylElement .G2 K (1 : Fin 2) * weylElement .G2 K (0 : Fin 2)) * xElement (τ := .G2) (1 : Fin 2) a *
        ((weylElement .G2 K (1 : Fin 2) * weylElement .G2 K (0 : Fin 2)))⁻¹).val := by
  have he : pinnedData .G2 (smallReeRoot 3) = (⟨1, by decide⟩, [0, 1], 1) := by
    apply pin_test <;> decide
  rw [smallReeX, pin_word _ _ _ he]
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.prod_cons, List.prod_nil, mul_one]
  rfl

theorem pin4 (a : K) :
    smallReeX K 4 a =
      (weylElement .G2 K (1 : Fin 2) * xElement (τ := .G2) (0 : Fin 2) a *
        (weylElement .G2 K (1 : Fin 2))⁻¹).val := by
  have he : pinnedData .G2 (smallReeRoot 4) = (⟨0, by decide⟩, [1], 1) := by
    apply pin_test <;> decide
  rw [smallReeX, pin_word _ _ _ he]
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.prod_cons, List.prod_nil, mul_one]
  rfl

theorem pin5 (a : K) :
    smallReeX K 5 a =
      ((weylElement .G2 K (0 : Fin 2) * weylElement .G2 K (1 : Fin 2)) * xElement (τ := .G2) (0 : Fin 2) a *
        ((weylElement .G2 K (0 : Fin 2) * weylElement .G2 K (1 : Fin 2)))⁻¹).val := by
  have he : pinnedData .G2 (smallReeRoot 5) = (⟨0, by decide⟩, [1, 0], 1) := by
    apply pin_test <;> decide
  rw [smallReeX, pin_word _ _ _ he]
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.prod_cons, List.prod_nil, mul_one]
  rfl

end Small

end GI.Equivalence.Ree
