module

public import GITheory.Algebra.Finite.InnerLabels
public import GITheory.Algebra.Finite.Splitting

@[expose] public section

/-!
# Recognizing a field among reduced finite algebras

A single Frobenius kernel detects failure of reducedness. For a reduced
algebra the primitive idempotents are exactly the separate field factors.
In particular a nonzero reduced algebra with at most one label is a domain.
-/

namespace GI.FiniteAlgebra.Solvable

open Module

variable {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime]

theorem reduced_of_ker (h : ∀ x : A, x^p = 0 → x = 0) : IsReduced A := by
  constructor
  rintro x ⟨n,hn⟩
  have he : x^(p^n) = 0 := pow_eq_zero_of_le
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _)) hn
  clear hn
  induction n with
  | zero => simpa using he
  | succ n ih =>
    rw [pow_succ,pow_mul] at he
    exact ih (h _ he)

section Product

variable {ι : Type*} [DecidableEq ι] {E : ι → Type*} [∀ i, Field (E i)]

theorem single_label (i : ι) : IsLabel (Pi.single i 1 : ∀ i, E i) := by
  refine ⟨?_,fun x => mul_comm _ x,?_,?_⟩
  · rw [isIdempotentElem_iff]
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne h]
  · intro h
    exact one_ne_zero (α := E i) (by simpa using congrFun h i)
  · intro a ha _ h
    have hz (j : ι) (hj : j ≠ i) : a j = 0 := by
      simpa [Pi.single_eq_of_ne hj] using (congrFun h j).symm
    by_cases hi : a i = 0
    · left
      funext j
      exact if hj : j = i then hj.symm ▸ hi else hz j hj
    · right
      funext j
      by_cases hj : j = i
      · subst j
        rw [Pi.single_eq_same]
        exact mul_left_cancel₀ hi ((congrFun ha.eq i).trans (mul_one _).symm)
      · rw [hz j hj,Pi.single_eq_of_ne hj]

theorem label_single {a : ∀ i, E i} (h : IsLabel a) : ∃ i, a = Pi.single i 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h.2.2.1
  have h₁ : a i = 1 := mul_left_cancel₀ hi ((congrFun h.1.eq i).trans (mul_one _).symm)
  have hm : Pi.single i (1 : E i) * a = Pi.single i 1 := by
    funext j
    by_cases hj : j = i
    · subst j; simp [h₁]
    · simp [Pi.single_eq_of_ne hj]
  have hs := single_label (E := E) i
  exact ⟨i,((h.2.2.2 _ hs.1 hs.2.1 hm).resolve_left hs.2.2.1).symm⟩

theorem label_iff_single (e : A ≃+* (∀ i, E i)) (a : A) :
    IsLabel a ↔ ∃ i, e a = Pi.single i 1 := by
  refine ⟨fun h => label_single (h.map e),?_⟩
  rintro ⟨i,hi⟩
  have h : IsLabel (e a) := hi.symm ▸ single_label i
  simpa only [RingEquiv.symm_apply_apply] using h.map e.symm

theorem domain_of_labels [Nontrivial A] (e : A ≃+* (∀ i, E i)) [Subsingleton (Label A)] :
    IsDomain A := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (e.injective.ne (one_ne_zero : (1 : A) ≠ 0))
  have he (j : ι) : j = i := by
    let a (k : ι) : Label A := ⟨_,(single_label (E := E) k).map e.symm⟩
    have h : (Pi.single j 1 : ∀ k, E k) = Pi.single i 1 :=
      e.symm.injective (congrArg Subtype.val (Subsingleton.elim (a j) (a i)))
    by_contra hn
    exact one_ne_zero (α := E j) (by simpa [Pi.single_eq_of_ne hn] using congrFun h j)
  let f := (Pi.evalRingHom E i).comp e.toRingHom
  apply Function.Injective.isDomain f
  intro x y h
  apply e.injective
  funext j
  rw [he j]
  exact h

end Product

theorem domain_of_unique [Finite A] [Nontrivial A] [IsReduced A] [Subsingleton (Label A)] :
    IsDomain A := by
  classical
  let _ (I : MaximalSpectrum A) := Ideal.Quotient.field I.asIdeal
  exact domain_of_labels (IsArtinianRing.equivPi A).toRingEquiv

end GI.FiniteAlgebra.Solvable
