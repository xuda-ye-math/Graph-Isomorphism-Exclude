module

public import GITheory.LogSquared.Classical.Cover

@[expose] public section

/-!
# A transversal for the covector stabilizer

Two matrices represent the same left coset precisely when their
inverse matrices have the same distinguished row. Only the forward
construction of a cover is needed below.
-/

namespace GI.LogSquared.Classical.Natural
open Matrix

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

abbrev first (ι : Type*) : Unit ⊕ ι := Sum.inl ()

theorem first_row (a : SpecialLinearGroup (Unit ⊕ ι) F)
    (h : ∀ j, a.val (first ι) j = if first ι = j then 1 else 0) :
    ∃ v b, a = block v b := by
  have h₁ : a.val.toBlocks₁₁ = 1 := by
    ext i j
    cases i; cases j
    simpa [first,toBlocks₁₁] using h (first ι)
  have h₂ : a.val.toBlocks₁₂ = 0 := by
    ext i j
    cases i
    simpa [first,toBlocks₁₂] using h (Sum.inr j)
  have e := fromBlocks_toBlocks a.val
  rw [h₁,h₂] at e
  have hd := congrArg Matrix.det e
  rw [det_fromBlocks_zero₁₂,det_one,one_mul,a.property] at hd
  exact ⟨fun i => a.val (Sum.inr i) (first ι),⟨_,hd⟩,Subtype.ext e.symm⟩

theorem transversal [Nonempty ι] :
    ∃ r : {v : Unit ⊕ ι → F // v ≠ 0} → SpecialLinearGroup (Unit ⊕ ι) F,
      ∀ a : SpecialLinearGroup (Unit ⊕ ι) F, ∃ i v b, a = r i * block v b := by
  let e : Unit ⊕ ι → F := Pi.single (first ι) 1
  have he : e ≠ 0 := fun h => one_ne_zero (α := F) (by
    simpa [e] using congrFun h (first ι))
  have get (v : {v : Unit ⊕ ι → F // v ≠ 0}) := transitive he v.property
  choose t ht using get
  refine ⟨fun v => (t v).transpose⁻¹,fun a => ?_⟩
  let z := a⁻¹.transpose • e
  have hz : z ≠ 0 := by
    intro h
    apply he
    have hw := congrArg (fun y => (a⁻¹.transpose)⁻¹ • y) h
    simpa [z] using hw
  let i : {v : Unit ⊕ ι → F // v ≠ 0} := ⟨z,hz⟩
  have hi := ht i
  change (t i).val *ᵥ Pi.single (first ι) 1 =
    (a⁻¹).val.transpose *ᵥ Pi.single (first ι) 1 at hi
  rw [mulVec_single_one,mulVec_single_one] at hi
  have hr : ∀ j, ((t i).transpose*a).val (first ι) j =
      if first ι = j then 1 else 0 := by
    intro j
    have hh : ((t i).transpose*a).val (first ι) j = (a⁻¹*a).val (first ι) j := by
      simp only [SpecialLinearGroup.coe_mul,Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => congrArg (· * a.val k j) (congrFun hi k)
    rw [hh,inv_mul_cancel,SpecialLinearGroup.coe_one,Matrix.one_apply]
  obtain ⟨v,b,hb⟩ := first_row _ hr
  exact ⟨i,v,b,by rw [← hb,inv_mul_cancel_left]⟩

variable {V K : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype F]

theorem entrance [Nonempty ι] (ρ : SpecialLinearGroup (Unit ⊕ ι) F →* (V ≃ₗ[K] V))
    {x : V} {n : ℕ} (h : Covered ((Pair.ofFull ρ).images x) n) :
    Covered (images ρ x) ((Nat.card F^(Fintype.card ι+1)-1)*n) := by
  classical
  obtain ⟨r,hr⟩ := transversal (F := F) (ι := ι)
  have he : Fintype.card {v : Unit ⊕ ι → F // v ≠ 0} =
      Nat.card F^(Fintype.card ι+1)-1 := by
    rw [Fintype.card_subtype_compl (fun v => v = 0),Fintype.card_subtype_eq,
      Fintype.card_fun,Fintype.card_sum,Fintype.card_unit,Nat.card_eq_fintype_card,add_comm]
  rw [← he]
  apply h.branch (fun i y => ρ (r i) y)
  intro a
  obtain ⟨i,v,b,rfl⟩ := hr a
  exact ⟨i,(v,b),by rw [images,map_mul,mul_apply_eq_comp,covered_block]⟩

end GI.LogSquared.Classical.Natural
