module

public import Equivalence.Ree.Words

@[expose] public section

/-!
# The F4 pins in the fixed positive root group

The defining formulas are evaluated at the certified witness indices,
including the order of the letters in each conjugation.
-/

noncomputable section

namespace GI.Equivalence.Ree

open _root_.CFSG.Blueprint.Chevalley _root_.CFSG.LieType.Chevalley
open _root_.CFSG.LieType.Ree _root_.CFSG.LieType.Ree.ReeTag
open GI.Wilson GI.Wilson.Point

namespace Large

variable {K : Type} [Field K]

theorem pin0 (a : K) :
    largeReeX K 0 a = (xElement (τ := .F4) (2 : Fin 4) a).val := by
  have he : largeReeRoot 0 = Pi.single (2 : Fin 4) 1 := by
    funext j
    fin_cases j <;> rfl
  erw [largeReeX, he, pinnedX_single]
  rfl

theorem pin1 (a : K) :
    largeReeX K 1 a = (xElement (τ := .F4) (1 : Fin 4) a).val := by
  have he : largeReeRoot 1 = Pi.single (1 : Fin 4) 1 := by
    funext j
    fin_cases j <;> rfl
  erw [largeReeX, he, pinnedX_single]
  rfl

theorem pin2 (a : K) :
    largeReeX K 2 a =
      (weylElement .F4 K (1 : Fin 4) * xElement (τ := .F4) (2 : Fin 4) a *
        (weylElement .F4 K (1 : Fin 4))⁻¹).val := by
  have he : pinnedData .F4 (largeReeRoot 2) = (⟨2, by decide⟩, [1], 1) := by
    apply pin_test <;> decide
  rw [largeReeX, pin_word _ _ _ he]
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.prod_cons, List.prod_nil, mul_one]
  rfl

theorem pin3 (a : K) :
    largeReeX K 3 a =
      (weylElement .F4 K (2 : Fin 4) * xElement (τ := .F4) (1 : Fin 4) a *
        (weylElement .F4 K (2 : Fin 4))⁻¹).val := by
  have he : pinnedData .F4 (largeReeRoot 3) = (⟨1, by decide⟩, [2], 1) := by
    apply pin_test <;> decide
  rw [largeReeX, pin_word _ _ _ he]
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.prod_cons, List.prod_nil, mul_one]
  rfl

end Large

end GI.Equivalence.Ree
