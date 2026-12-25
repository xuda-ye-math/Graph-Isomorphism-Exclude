module

public import Mathlib.LinearAlgebra.RootSystem.GeckConstruction.Relations

@[expose] public section

/-!
# The Cartan columns and the two exceptional root columns

The exceptional columns come from a single Cartan entry. The
involution exchanging positive and negative roots interchanges them.
-/

namespace GI.Geck.Bruhat.Mixed

open RootPairing RootPairing.GeckConstruction Set
open scoped Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] [DecidableEq ι]
  {i j : b.support} {k : ι}

theorem e_absent (hne : P.root k ≠ -P.root i)
    (h : P.root i + P.root k ∉ range P.root) : ⁅e i,v b k⁆ = 0 := by
  let := P.indexNeg
  have hx : k ≠ -i := fun he => hne (by rw [he]; simp)
  have hh (x : ι) : P.root x ≠ P.root i + P.root k := fun he => h ⟨x,he⟩
  ext (x | x) <;> simp [e,hx,hh,-indexNeg_neg]

theorem f_absent (hne : k ≠ j) (h : P.root k - P.root j ∉ range P.root) :
    ⁅f j,v b k⁆ = 0 := by
  have hh (x : ι) : P.root x ≠ P.root k - P.root j := fun he => h ⟨x,he⟩
  ext (x | x) <;> simp [f,hne,hh]

theorem cartan_column (hij : i ≠ j) (r : b.support) : ⁅⁅e i,f j⁆,u r⁆ = 0 := by
  let := P.indexNeg
  have hne : (i : ι) ≠ j := fun h => hij (Subtype.ext h)
  have hf : ⁅f j,u r⁆ = |b.cartanMatrix j r| • v b (-j) := by
    ext (x | x) <;> simp [f,Pi.single_apply]
  have he : ⁅e i,v b (-j)⁆ = 0 :=
    e_absent (by simp [hne.symm])
      (by simpa [sub_eq_add_neg] using b.sub_notMem_range_root i.property j.property)
  rw [lie_lie,hf,e_lie_u,lie_smul,lie_smul,he,
    f_absent hne (b.sub_notMem_range_root i.property j.property)]
  simp

theorem simple_column (hij : i ≠ j) : ⁅⁅e i,f j⁆,v b j⁆ = 0 := by
  have hne : (i : ι) ≠ j := fun h => hij (Subtype.ext h)
  rw [lie_lie,f_lie_v_same,e_lie_u,sub_eq_zero]
  by_cases h : P.root i + P.root j ∈ range P.root
  · obtain ⟨l,hl⟩ := h
    have he : ⁅e i,v b j⁆ = v b l := by
      rw [e_lie_v_ne hl,b.chainBotCoeff_eq_zero]
      simp
    have ht := chainTopCoeff_of_add (b.linearIndependent_pair_of_ne hij.symm) hl
    rw [he,f_lie_v_ne hl,b.cartanMatrix_eq_neg_chainTopCoeff hij,ht,abs_neg,
      abs_of_nonneg (by positivity)]
    simp
  · rw [e_absent (b.root_ne_neg_of_ne j.property i.property hne.symm) h,
      (b.cartanMatrix_apply_eq_zero_iff hij).mpr h]
    simp

theorem opposite_column (hij : i ≠ j) :
    letI := P.indexNeg
    ⁅⁅e i,f j⁆,v b (-i)⁆ = 0 := by
  let := P.indexNeg
  have hw : ω b *ᵥ v b i = v b (-i) := by
    ext (x | x) <;> simp [ω,Pi.single_apply]
  have h : ⁅e j,f i⁆ *ᵥ v b i = 0 := simple_column hij.symm
  change ⁅e i,f j⁆ *ᵥ v b (-i) = 0
  rw [← hw,Matrix.mulVec_mulVec,lie_e_f_mul_ω,← Matrix.mulVec_mulVec,h,Matrix.mulVec_zero]

end GI.Geck.Bruhat.Mixed
