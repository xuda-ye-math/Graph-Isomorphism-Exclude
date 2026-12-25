module

public import GITheory.Group.Semisimple.Projective

@[expose] public section

/-!
# Generating elementary transvections by a cyclic torus

Over a finite field every element is a difference of squares. Hence
the transvection of coefficient one and a generator of the diagonal
torus generate all transvections at a fixed pair of indices.
-/

namespace GI.LinearRoot

open Matrix Matrix.SpecialLinearGroup

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
variable {i j : ι} (hij : i ≠ j)

theorem diff_sq [Finite F] (x : F) : ∃ a b : F, a^2 - b^2 = x := by
  by_cases h : (2 : F) = 0
  · have hs : Function.Injective (fun a : F => a^2) := by
      intro a b he
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h'|h'
      · exact h'
      · exact h'.trans (neg_eq_of_add_eq_zero_left (by rw [← two_mul,h,zero_mul]))
    obtain ⟨a,ha⟩ := Finite.surjective_of_injective hs x
    exact ⟨a,0,by simpa using ha⟩
  · refine ⟨(x+1)/2,(x-1)/2,?_⟩
    field_simp
    ring

noncomputable def diag : Fˣ →* SpecialLinearGroup ι F :=
  MonoidHom.mk' (fun c => diag2n hij (c : F) c.ne_zero) (by
    intro a b
    apply SpecialLinearGroup.ext
    intro k l
    rw [coe_mul,diag2n_coe,diag2n_coe,diag2n_coe,diagonal_mul_diagonal]
    by_cases hl : k = l
    · subst l
      by_cases hk : k = i
      · subst k
        simp
      · by_cases hj : k = j
        · subst k
          simp [hk,mul_comm]
        · simp [hk,hj]
    · rw [diagonal_apply_ne _ hl, diagonal_apply_ne _ hl])

theorem diag_swap (c : Fˣ) : diag hij.symm c = diag hij c⁻¹ := by
  apply SpecialLinearGroup.ext
  intro k l
  change (diag2n hij.symm _ c.ne_zero).val k l = (diag2n hij _ (c⁻¹).ne_zero).val k l
  rw [diag2n_coe,diag2n_coe]
  by_cases hk : k = i
  · subst k
    simp [diagonal_apply,hij]
  · by_cases hj : k = j
    · subst k
      simp [diagonal_apply,hk]
    · simp [diagonal_apply,hk,hj]

theorem all_coeff [Finite F] (L : Subgroup (SpecialLinearGroup ι F))
    (ht : transvection hij (1 : F) ∈ L) {c : Fˣ} (hc : ∀ y, y ∈ Submonoid.powers c)
    (hd : diag hij c ∈ L) (x : F) : transvection hij x ∈ L := by
  have hs (a : F) : transvection hij (a^2) ∈ L := by
    by_cases h : a = 0
    · simp [h]
    let u : Fˣ := Units.mk0 a h
    have hu : diag hij u ∈ L := by
      obtain ⟨n,hn⟩ := (Submonoid.mem_powers_iff _ _).mp (hc u)
      rw [← hn,map_pow]
      exact L.pow_mem hd n
    have hm := L.mul_mem hu ht
    have he : diag hij u * transvection hij (1 : F) =
        transvection hij (a^2) * diag hij u := by
      have he := diag_action hij u 1
      rw [mul_one] at he
      exact he
    rw [he] at hm
    exact (L.mul_mem_cancel_right hu).mp hm
  obtain ⟨a,b,rfl⟩ := diff_sq x
  rw [sub_eq_add_neg,transvection_add,← transvection_inv]
  exact L.mul_mem (hs a) (L.inv_mem (hs b))

end GI.LinearRoot
