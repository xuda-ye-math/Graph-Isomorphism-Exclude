module

public import GITheory.Group.LinearRoot.Torus

@[expose] public section

/-!
# Elementary matrices generate the special linear group

The calculation is independent of finiteness of the coefficient field.
It gives an explicit six-transvection expression for every two-entry
diagonal element and a three-index commutator identity.
-/

namespace GI.LinearRoot

open Matrix Matrix.SpecialLinearGroup

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
variable {i j k : ι} (hij : i ≠ j)

local notation "u" => SpecialLinearGroup.transvection

theorem eq_of_apply {g h : SpecialLinearGroup ι F}
    (he : ∀ v : ι → F, ∀ l, (g • v) l = (h • v) l) : g = h :=
  Subtype.ext (Matrix.mulVec_injective (funext fun v => funext (he v)))

theorem root_apply (x : F) (v : ι → F) (l : ι) :
    (u hij x • v) l = v l + if l = i then x * v j else 0 := by
  rw [SpecialLinearGroup.smul_def,Matrix.smul_eq_mulVec,transvection_coe,add_mulVec,
    one_mulVec,single_mulVec_eq]
  by_cases h : l = i <;> simp [h]

theorem diag_apply (a : Fˣ) (v : ι → F) (l : ι) :
    (diag hij a • v) l =
      (if l = i then (a : F) else if l = j then (a : F)⁻¹ else 1) * v l := by
  change (diag2n hij _ a.ne_zero • v) l = _
  rw [SpecialLinearGroup.smul_def,Matrix.smul_eq_mulVec,diag2n_coe,mulVec_diagonal]

theorem elementary_relation (hjk : j ≠ k) (hik : i ≠ k) (a b : F) :
    u hij a * u hjk b = u hik (a*b) * (u hjk b * u hij a) := by
  apply eq_of_apply
  intro v l
  by_cases hi : l = i
  · subst l
    simp [mul_smul, root_apply,hij,hjk.symm,hik.symm]
    ring
  · by_cases hj : l = j
    · subst l
      simp [mul_smul,root_apply,hi,hik.symm]
    · simp [mul_smul,root_apply,hi,hj]

noncomputable def swapRoot (a : Fˣ) : SpecialLinearGroup ι F :=
  u hij (a : F) * u hij.symm (-(a : F)⁻¹) * u hij (a : F)

theorem swap_apply (a : Fˣ) (v : ι → F) (l : ι) :
    (swapRoot hij a • v) l =
      if l = i then (a : F) * v j else if l = j then -(a : F)⁻¹ * v i else v l := by
  by_cases hi : l = i
  · subst l
    simp [swapRoot,mul_smul,root_apply,hij,hij.symm]
    field_simp
    ring
  · by_cases hj : l = j
    · subst l
      simp [swapRoot,mul_smul,root_apply,hi]
      field_simp
      ring
    · simp [swapRoot,mul_smul,root_apply,hi,hj]

theorem diag_swapRoot (a : Fˣ) : diag hij a * swapRoot hij 1 = swapRoot hij a := by
  apply eq_of_apply
  intro v l
  by_cases hi : l = i
  · subst l
    simp [mul_smul,diag_apply,swap_apply]
  · by_cases hj : l = j
    · subst l
      simp [mul_smul,diag_apply,swap_apply,hi]
    · simp [mul_smul,diag_apply,swap_apply,hi,hj]

theorem swap_mem (H : Subgroup (SpecialLinearGroup ι F))
    (hx : ∀ a : F, u hij a ∈ H) (hy : ∀ a : F, u hij.symm a ∈ H) (a : Fˣ) :
    swapRoot hij a ∈ H :=
  H.mul_mem (H.mul_mem (hx _) (hy _)) (hx _)

theorem diag_mem (H : Subgroup (SpecialLinearGroup ι F))
    (hx : ∀ a : F, u hij a ∈ H) (hy : ∀ a : F, u hij.symm a ∈ H) (a : Fˣ) :
    diag hij a ∈ H := by
  apply (H.mul_mem_cancel_right (swap_mem hij H hx hy 1)).mp
  rw [diag_swapRoot]
  exact swap_mem hij H hx hy a

theorem generate [Nontrivial ι] (H : Subgroup (SpecialLinearGroup ι F))
    (hx : ∀ i j, ∀ h : i ≠ j, ∀ a : F, u h a ∈ H) (g : SpecialLinearGroup ι F) :
    g ∈ H := by
  apply diagonal_transvection_induction' (fun z => z ∈ H) g _ hx (fun _ _ => H.mul_mem)
  intro i j h a ha
  exact diag_mem h H (hx _ _ h) (hx _ _ h.symm) (Units.mk0 a ha)

end GI.LinearRoot
