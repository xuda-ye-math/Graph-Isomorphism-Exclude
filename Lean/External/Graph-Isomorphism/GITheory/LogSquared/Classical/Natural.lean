module

public import GITheory.Group.LinearRoot.Elements

@[expose] public section

/-!
# Transitivity on nonzero columns

Normalize a single pivot and then clear the remaining coordinates.
The argument works over fields of any characteristic, including two.
-/

namespace GI.LogSquared.Classical.Natural
open Matrix

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

theorem clear (i : ι) (s : Finset ι) (v : ι → F) (hv : v i = 1) :
    ∃ a : SpecialLinearGroup ι F, (a • v) i = 1 ∧ ∀ j ∈ s, j ≠ i → (a • v) j = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simpa,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨a,ha,hs⟩ := ih
    by_cases h : j = i
    · exact ⟨a,ha,fun k hk hn => hs k ((Finset.mem_insert.mp hk).resolve_left
        (fun e => hn (e.trans h))) hn⟩
    refine ⟨SpecialLinearGroup.transvection h (-(a • v) j) * a,?_,?_⟩
    · simp [mul_smul,LinearRoot.root_apply,Ne.symm h,ha]
    intro k hk hn
    rcases Finset.mem_insert.mp hk with rfl|hks
    · simp [mul_smul,LinearRoot.root_apply,ha]
    · have hkj : k ≠ j := by rintro rfl; exact hj hks
      simp [mul_smul,LinearRoot.root_apply,hkj,hs k hks hn]

variable [Nontrivial ι]

theorem pivot (i : ι) (v : ι → F) (hv : v ≠ 0) :
    ∃ a : SpecialLinearGroup ι F, (a • v) i = 1 := by
  by_cases h : v i = 0
  · obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra! hn
      exact hv (funext hn)
    have hij : i ≠ j := by rintro rfl; exact hj h
    exact ⟨SpecialLinearGroup.transvection hij (v j)⁻¹, by
      simp [LinearRoot.root_apply,h,hj]⟩
  obtain ⟨j,hj⟩ := exists_ne i
  refine ⟨LinearRoot.diag hj.symm (Units.mk0 (v i) h)⁻¹,?_⟩
  rw [LinearRoot.diag_apply]
  simp [h]

theorem standard (i : ι) (v : ι → F) (hv : v ≠ 0) :
    ∃ a : SpecialLinearGroup ι F, a • v = Pi.single i 1 := by
  obtain ⟨a,ha⟩ := pivot i v hv
  obtain ⟨b,hb,hs⟩ := clear i Finset.univ _ ha
  refine ⟨b*a,?_⟩
  rw [mul_smul]
  funext j
  by_cases h : j = i
  · subst j; simpa using hb
  · simp [h,hs j (Finset.mem_univ _) h]

theorem transitive {v w : ι → F} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ a : SpecialLinearGroup ι F, a • v = w := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  obtain ⟨a,ha⟩ := standard i v hv
  obtain ⟨b,hb⟩ := standard i w hw
  exact ⟨b⁻¹*a,by rw [mul_smul,ha,← hb,inv_smul_smul]⟩

end GI.LogSquared.Classical.Natural
