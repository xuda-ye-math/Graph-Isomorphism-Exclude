module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Algebra.Group.Subgroup.Pointwise

@[expose] public section

/-!
# The order bound for the Carmichael presentation

Adding one generator to a family satisfying the cubic and pair relations
adds at most three more cosets than there are old generators. We count by
a covering, so neither distinctness of representatives nor finiteness of
the ambient group is needed.
-/

namespace GI.Auxiliary.SingleExponential.Central

open Subgroup

structure Relations {I Y : Type*} [Group Y] (f : I → Y) : Prop where
  cube (i : I) : f i ^ 3 = 1
  pair (i j : I) : i ≠ j → (f i * f j) ^ 2 = 1

namespace Relations

variable {I Y : Type*} [Group Y] {f : I → Y} (h : Relations f)

theorem square {x : Y} (hx : x ^ 3 = 1) : x*x = x⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rwa [← pow_two,← pow_succ]

include h

theorem switch {i j : I} (hne : i ≠ j) : f i * f j = (f j)⁻¹ * (f i)⁻¹ := by
  rw [← mul_inv_rev]
  exact eq_inv_of_mul_eq_one_left ((pow_two _).symm.trans (h.pair i j hne))

private theorem back {i j : I} (hne : i ≠ j) : (f i)⁻¹ * (f j)⁻¹ = f j * f i :=
  (h.switch hne.symm).symm

private theorem across {i j : I} (hne : i ≠ j) :
    f i * (f j)⁻¹ = (f j)⁻¹ * ((f i)⁻¹ * f j) := by
  rw [← square (h.cube j),← mul_assoc,h.switch hne,mul_assoc,square (h.cube j)]

open scoped Classical in
private theorem cover (s : Finset I) (z : I) (hz : z ∉ s) :
    let H := closure (f '' (s : Set I))
    let R := insert 1 (insert (f z) (insert (f z)⁻¹ (s.image fun i => (f z)⁻¹*f i)))
    ∀ x ∈ closure (f '' (↑(insert z s) : Set I)), ∃ a : H × R, a.1.val * a.2.val = x := by
  intro H R
  have one : 1 ∈ R := Finset.mem_insert_self _ _
  have pos : f z ∈ R := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have neg : (f z)⁻¹ ∈ R := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_insert_self _ _))
  have tail {i} (hi : i ∈ s) : (f z)⁻¹*f i ∈ R := Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)))
  have old {i} (hi : i ∈ s) : f i ∈ H := subset_closure ⟨i,hi,rfl⟩
  have ne {i} (hi : i ∈ s) : z ≠ i := fun e => hz (e.symm ▸ hi)
  have step (y : Y) (hy : y ∈ R) (j : I) (hj : j ∈ insert z s) :
      ∃ a : H × R, a.1.val * a.2.val = y * f j := by
    simp only [R,Finset.mem_insert,Finset.mem_image] at hy
    rcases Finset.mem_insert.mp hj with he | hj
    · subst j
      rcases hy with rfl | rfl | rfl | ⟨i,hi,rfl⟩
      · exact ⟨(1,⟨f z,pos⟩),rfl⟩
      · exact ⟨(1,⟨_,neg⟩),(one_mul _).trans (square (h.cube z)).symm⟩
      · exact ⟨(1,⟨_,one⟩),(one_mul _).trans (inv_mul_cancel _).symm⟩
      · refine ⟨(⟨_,H.inv_mem (old hi)⟩,⟨_,tail hi⟩),?_⟩
        change (f i)⁻¹ * ((f z)⁻¹ * f i) = _
        rw [← h.across (ne hi),mul_assoc,h.switch (ne hi).symm,← mul_assoc,
          ← mul_inv_rev,square (h.cube z),inv_inv]
    rcases hy with rfl | rfl | rfl | ⟨i,hi,rfl⟩
    · exact ⟨(⟨_,old hj⟩,⟨_,one⟩),(mul_one _).trans (one_mul _).symm⟩
    · exact ⟨(⟨_,H.inv_mem (old hj)⟩,⟨_,neg⟩),(h.switch (ne hj)).symm⟩
    · exact ⟨(1,⟨_,tail hj⟩),one_mul _⟩
    by_cases e : i = j
    · subst i
      refine ⟨(⟨_,old hj⟩,⟨_,pos⟩),?_⟩
      rw [mul_assoc,square (h.cube j),h.back (ne hj)]
    refine ⟨(⟨_,H.mul_mem (old hj) (H.inv_mem (old hi))⟩,⟨_,tail hi⟩),?_⟩
    change f j * (f i)⁻¹ * ((f z)⁻¹ * f i) = _
    rw [mul_assoc,← h.across (ne hi),mul_assoc (f z)⁻¹,h.switch e,← mul_assoc (f z)⁻¹,
      h.back (ne hj),mul_assoc]
  let P := fun x => ∃ a : H × R, a.1.val * a.2.val = x
  have move {x : Y} (hx : P x) {j : I} (hj : j ∈ insert z s) : P (x * f j) := by
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,hb⟩ := step a.2.val a.2.property j hj
    refine ⟨(a.1*b.1,b.2),?_⟩
    rw [mul_assoc,← hb]
    exact mul_assoc _ _ _
  intro x hx
  refine closure_induction_right (p := fun y _ => P y) ⟨(1,⟨_,one⟩),one_mul _⟩ ?_ ?_ hx
  · rintro _ _ _ ⟨j,hj,rfl⟩ hy
    exact move hy hj
  rintro _ _ _ ⟨j,hj,rfl⟩ hy
  rw [← square (h.cube j),← mul_assoc]
  exact move (move hy hj) hj

private theorem bound_on (s : Finset I) :
    Finite (closure (f '' (s : Set I))) ∧
      2 * Nat.card (closure (f '' (s : Set I))) ≤ (s.card+2).factorial := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.coe_empty,Set.image_empty,closure_empty,Finset.card_empty]
    exact ⟨inferInstance,by simp⟩
  | @insert z s hz ih =>
    let H := closure (f '' (s : Set I))
    let K := closure (f '' (↑(insert z s) : Set I))
    let A := s.image fun i => (f z)⁻¹*f i
    let R := insert 1 (insert (f z) (insert (f z)⁻¹ A))
    have : Finite H := ih.1
    choose a ha using fun x : K => h.cover s z hz x.val x.property
    have hi : Function.Injective a := fun x y he => Subtype.ext (by
      rw [← ha x,← ha y,he])
    refine ⟨Finite.of_injective _ hi,?_⟩
    have hr : R.card ≤ s.card+3 := by
      unfold R
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le)))))
    have hc : Nat.card K ≤ Nat.card H * R.card := by
      rw [← Fintype.card_coe R,← Nat.card_eq_fintype_card,← Nat.card_prod]
      exact Nat.card_le_card_of_injective a hi
    rw [Finset.card_insert_of_notMem hz,Nat.factorial_succ,mul_comm (s.card+1+1+1)]
    exact (Nat.mul_le_mul_left 2 hc).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul ih.2 hr)

theorem bound [Fintype I] :
    Finite (closure (Set.range f)) ∧
      2 * Nat.card (closure (Set.range f)) ≤ (Fintype.card I + 2).factorial := by
  simpa only [Finset.coe_univ,Set.image_univ,Finset.card_univ] using h.bound_on Finset.univ

end Relations

end GI.Auxiliary.SingleExponential.Central
