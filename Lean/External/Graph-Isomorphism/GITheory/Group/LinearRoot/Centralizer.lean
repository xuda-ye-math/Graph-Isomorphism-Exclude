module

public import GITheory.Group.LinearRoot.Heisenberg

@[expose] public section

/-!
# Centralizer of the elementary Heisenberg subgroup

Commuting projectively with a root element is equivalent to commuting
with its distinguished unipotent lift. For a prescribed row i and
column j, the centralizer consists projectively of the root elements
at (i,j).
-/

namespace GI.LinearRoot

open Matrix Matrix.SpecialLinearGroup

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
variable {i j : ι}

local notation "u" => SpecialLinearGroup.transvection

def proj (ι F : Type*) [Fintype ι] [DecidableEq ι] [Field F] :
    SpecialLinearGroup ι F →* ProjectiveSpecialLinearGroup ι F :=
  QuotientGroup.mk' _

theorem proj_surj : Function.Surjective (proj ι F) := QuotientGroup.mk'_surjective _

theorem central_power [Fintype F] (g : SpecialLinearGroup ι F)
    (hg : g ∈ Subgroup.center (SpecialLinearGroup ι F)) : g ^ Fintype.card F = g := by
  obtain ⟨r,_,hr⟩ := SpecialLinearGroup.mem_center_iff.mp hg
  apply Subtype.ext
  rw [coe_pow,← hr,← map_pow,FiniteField.pow_card]

theorem commute_lift [Finite F] (g : SpecialLinearGroup ι F) (hij : i ≠ j) (a : F)
    (h : Commute (proj ι F g) (proj ι F (u hij a))) : Commute g (u hij a) := by
  let := Fintype.ofFinite F
  let x := u hij a
  let y := MulAut.conj g x
  have he : proj ι F x = proj ι F y := by
    change proj ι F x = proj ι F (g * x * g⁻¹)
    rw [map_mul,map_mul,map_inv,h.eq,mul_inv_cancel_right]
  let z := x⁻¹ * y
  have hz : z ∈ Subgroup.center (SpecialLinearGroup ι F) := QuotientGroup.eq.mp he
  have hq : x ^ Fintype.card F = 1 := by
    rw [show x = u hij a from rfl,root_pow,nsmul_eq_mul,Nat.cast_card_eq_zero,
      zero_mul,transvection_coeff_zero]
  have hy : y ^ Fintype.card F = 1 := by
    unfold y
    rw [← map_pow,hq,map_one]
  have hm : x * z = y := mul_inv_cancel_left _ _
  have hc : Commute x z := Subgroup.mem_center_iff.mp hz _
  rw [← hm,hc.mul_pow,hq,one_mul,central_power _ hz] at hy
  rw [hy,mul_one] at hm
  exact mul_inv_eq_iff_eq_mul.mp hm.symm

theorem commute_single (g : SpecialLinearGroup ι F) (hij : i ≠ j)
    (h : Commute g (u hij (1 : F))) :
    g.val * single i j 1 = single i j 1 * g.val := by
  have he := congrArg (fun m : SpecialLinearGroup ι F => m.val) h.eq
  rw [coe_mul,coe_mul,transvection_coe,mul_add,add_mul,mul_one,one_mul] at he
  exact add_left_cancel he

theorem matrix_shape (g : SpecialLinearGroup ι F) (hij : i ≠ j)
    (hr : ∀ k, ∀ h : i ≠ k, Commute g (u h (1 : F)))
    (hc : ∀ k, ∀ h : k ≠ j, Commute g (u h (1 : F))) :
    ∃ a : F, g.val = Matrix.scalar ι (g.val i i) * (u hij a).val := by
  have hd (k : ι) : g.val k k = g.val i i := by
    by_cases hk : i = k
    · subst k; rfl
    have he := congrArg (fun M : Matrix ι ι F => M i k) (commute_single _ hk (hr k hk))
    simpa [mul_single_apply_same,single_mul_apply_same] using he.symm
  have hrow (k l : ι) (hk : k ≠ i) (hl : l ≠ k) : g.val k l = 0 := by
    have he := congrArg (fun M : Matrix ι ι F => M i l)
      (commute_single _ hk.symm (hr k hk.symm))
    simpa [mul_single_apply_of_ne _ _ _ _ _ hl,single_mul_apply_same] using he.symm
  have hcol (k l : ι) (hl : l ≠ j) (hk : k ≠ l) : g.val k l = 0 := by
    have he := congrArg (fun M : Matrix ι ι F => M k j) (commute_single _ hl (hc l hl))
    simpa [mul_single_apply_same,single_mul_apply_of_ne _ _ _ _ _ hk] using he
  have hn : g.val i i ≠ 0 := by
    intro hn
    have he : g.val *ᵥ Pi.single i 1 = 0 := by
      rw [mulVec_single]
      ext k
      by_cases h : k = i
      · subst k
        simp [hn]
      · simp [hcol k i hij h]
    have hi : g⁻¹.val *ᵥ g.val *ᵥ Pi.single i 1 = Pi.single i 1 := by
      rw [mulVec_mulVec,← coe_mul,inv_mul_cancel,coe_one,one_mulVec]
    rw [he,mulVec_zero] at hi
    have hz := congrFun hi i
    simp at hz
  refine ⟨g.val i j / g.val i i,?_⟩
  ext k l
  rw [Matrix.scalar_apply,diagonal_mul,transvection_coe,Matrix.add_apply]
  by_cases hkl : k = l
  · subst l
    rw [hd k,one_apply_eq]
    by_cases hki : k = i
    · subst k
      simp [hij.symm]
    · simp [Ne.symm hki]
  · rw [one_apply_ne hkl,zero_add]
    by_cases hki : k = i
    · subst k
      by_cases hlj : l = j
      · subst l
        rw [single_apply_same,mul_div_cancel₀ _ hn]
      · simp [hcol i l hlj hkl,Ne.symm hlj]
    · simp [hrow k l hki (Ne.symm hkl),Ne.symm hki]

theorem centralizer [Finite F] (g : ProjectiveSpecialLinearGroup ι F) (hij : i ≠ j)
    (hr : ∀ k, ∀ h : i ≠ k, Commute g (proj ι F (u h (1 : F))))
    (hc : ∀ k, ∀ h : k ≠ j, Commute g (proj ι F (u h (1 : F)))) :
    ∃ a : F, g = proj ι F (u hij a) := by
  obtain ⟨z,rfl⟩ := proj_surj g
  obtain ⟨a,ha⟩ := matrix_shape z hij
    (fun _ h => commute_lift z h _ (hr _ h)) (fun _ h => commute_lift z h _ (hc _ h))
  refine ⟨a,?_⟩
  let w := z * (u hij a)⁻¹
  have he : w.val = Matrix.scalar ι (z.val i i) := by
    rw [show w = _ from rfl,coe_mul]
    nth_rw 1 [ha]
    rw [mul_assoc,← coe_mul,mul_inv_cancel,coe_one,mul_one]
  have hw : w ∈ Subgroup.center (SpecialLinearGroup ι F) := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply Subtype.ext
    rw [coe_mul y w,coe_mul w y,he]
    exact (Matrix.scalar_comm _ (fun _ => Commute.all _ _) _).symm
  have hq : proj ι F w = 1 := (QuotientGroup.eq_one_iff w).mpr hw
  unfold w at hq
  rw [map_mul,map_inv,mul_inv_eq_one] at hq
  exact hq

end GI.LinearRoot
