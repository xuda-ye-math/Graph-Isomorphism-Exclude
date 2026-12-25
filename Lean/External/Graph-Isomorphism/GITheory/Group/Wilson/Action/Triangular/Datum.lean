module

public import GITheory.Group.Wilson.Action.Triangular.Torus
public import GITheory.Group.Wilson.Action.Membership
public import GITheory.Group.Height.Outer.Wilson.Datum.Basic
public import GITheory.Group.Height.Outer.Geck.Bruhat.Normalizer

@[expose] public section

/-!
# Separation in the large Ree Bruhat datum

The two concrete flags provide the separation hypothesis. The
normalizer formula then follows under the stated Bruhat laws and
either the cell cover or the generation hypothesis.
-/

namespace GI.Wilson

variable {F : Type*} [Field F] [CharP F 2] {τ : F ≃+* F} (hτ : Twist τ)

theorem datum_opposite_eq_negative : (datum hτ).opposite = negative hτ := by
  change (⨆ i : Fin 16, ⨆ _ : ¬ i.val < 8, X hτ i) = _
  simp only [not_lt,negative]

theorem datum_opposite_disjoint : Disjoint (datum hτ).opposite (datum hτ).U := by
  rw [datum_opposite_eq_negative]
  exact (positive_disjoint_negative hτ).symm

variable [Finite F]

theorem X_ne_bot (i : Fin 16) : X hτ i ≠ ⊥ := by
  intro he
  have hx := elem_mem hτ i 1 0
  rw [he,Subgroup.mem_bot] at hx
  have hz : elem hτ i 0 0 = 1 := Subtype.ext (rootElt_zero hτ i)
  exact one_ne_zero (elem_first hτ i 1 0 0 0 (hx.trans hz.symm))

theorem datum_separated : (datum hτ).Separated := by
  refine ⟨X_ne_bot hτ,?_⟩
  intro i hi
  exact (positive_disjoint_negative hτ).symm.mono_left
    (X_le_negative hτ (i := i) (not_lt.mp hi))

theorem datum_normalizer_of_cells (h : (datum hτ).Laws) (cells : (datum hτ).Cells) :
    Subgroup.normalizer (positive hτ : Set (group τ)) = positive hτ ⊔ H τ :=
  (datum hτ).normalizer_U_of_cells h (datum_separated hτ) cells

theorem datum_normalizer (h : (datum hτ).Laws) (gen : (datum hτ).Generated) :
    Subgroup.normalizer (positive hτ : Set (group τ)) = positive hτ ⊔ H τ :=
  (datum hτ).normalizer_U h (datum_separated hτ) gen

end GI.Wilson
