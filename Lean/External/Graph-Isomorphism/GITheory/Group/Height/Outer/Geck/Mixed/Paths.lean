module

public import GITheory.Group.Height.Outer.Geck.Mixed.Columns
public import GITheory.Group.Height.Outer.Geck.Mixed.Diamond

@[expose] public section

/-!
# Mixed products on ordinary root columns

If the final weight is absent then both paths vanish. Otherwise
Geck's root membership equivalence leaves either two vanishing
first steps or two paths with the same final coefficient.
-/

namespace GI.Geck.Bruhat.Mixed

open RootPairing RootPairing.GeckConstruction Set
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] [DecidableEq ι]
  {i j : b.support} {k : ι}

theorem absent_column (hkj : k ≠ j) (hki : P.root k ≠ -P.root i)
    (hn : P.root k + P.root i - P.root j ∉ range P.root) :
    ⁅⁅e i,f j⁆,v b k⁆ = 0 := by
  have hne : P.root k ≠ P.root j - P.root i :=
    fun he => b.sub_notMem_range_root j.property i.property ⟨k,he⟩
  have h₁ : ⁅e i,⁅f j,v b k⁆⁆ = 0 := by
    by_cases hm : P.root k - P.root j ∈ range P.root
    · obtain ⟨m,hm⟩ := hm
      have he : P.root m ≠ -P.root i := by
        rw [hm,ne_eq,sub_eq_iff_eq_add,add_comm,← sub_eq_add_neg]
        exact hne
      have hx : P.root i + P.root m ∉ range P.root := by
        convert hn using 1
        rw [hm]
        abel
      rw [f_lie_v_ne (sub_eq_iff_eq_add.mp hm.symm),lie_smul,e_absent he hx,smul_zero]
    · rw [f_absent hkj hm,lie_zero]
  have h₂ : ⁅f j,⁅e i,v b k⁆⁆ = 0 := by
    by_cases hl : P.root i + P.root k ∈ range P.root
    · obtain ⟨l,hl⟩ := hl
      have hf : l ≠ j := by
        rintro rfl
        apply hne
        rw [hl,add_sub_cancel_left]
      have hx : P.root l - P.root j ∉ range P.root := by rwa [hl,add_comm]
      rw [e_lie_v_ne hl,lie_smul,f_absent hf hx,smul_zero]
    · rw [e_absent hki hl,lie_zero]
  rw [lie_lie,h₁,h₂,sub_zero]

theorem ordinary_column [P.IsReduced] (hij : i ≠ j) (hkj : k ≠ j)
    (hki : P.root k ≠ -P.root i) : ⁅⁅e i,f j⁆,v b k⁆ = 0 := by
  have hne : (i : ι) ≠ j := fun h => hij (Subtype.ext h)
  by_cases hn : P.root k + P.root i - P.root j ∈ range P.root
  swap
  · exact absent_column hkj hki hn
  have hiff := b.root_sub_mem_iff_root_add_mem i j k hne i.property j.property hkj hki hn
  rw [lie_lie,sub_eq_zero]
  by_cases hm : P.root k - P.root j ∈ range P.root
  swap
  · have hl : P.root i + P.root k ∉ range P.root := by rwa [add_comm,← hiff]
    rw [f_absent hkj hm,e_absent hki hl,lie_zero,lie_zero]
  obtain ⟨l,hl⟩ := hiff.mp hm
  obtain ⟨m,hm⟩ := hm
  have h := diamond i.property j.property hne hl.symm hm.symm hn
  obtain ⟨n,hn⟩ := hn
  have he : P.root n = P.root i + P.root m := by rw [hn,hm]; abel
  have hf : P.root l = P.root n + P.root j := by rw [hn,sub_add_cancel,hl]
  have hl' : P.root l = P.root i + P.root k := by rw [hl,add_comm]
  rw [f_lie_v_ne (sub_eq_iff_eq_add.mp hm.symm),e_lie_v_ne hl',lie_smul,lie_smul,
    e_lie_v_ne he,f_lie_v_ne hf,smul_smul,smul_smul]
  congr 1
  rw [mul_comm,mul_comm ((P.chainBotCoeff i k : ℤ) + 1)]
  exact_mod_cast h

end GI.Geck.Bruhat.Mixed
