module

public import GITheory.Abelian.Letters.Flip

@[expose] public section

/-!
# Counting simultaneous choices of supports and orientations
-/

namespace GI.Abelian.Letters

open Module

variable {R : Type*} [Ring R]

namespace Blocks

variable {J : Type*} [DecidableEq J] {I : Type*} (s : I → Finset J)

abbrev Faces := Σ i, ↥(s i).powerset

omit [DecidableEq J] in
theorem card_faces [Fintype I] {k : ℕ} (h : ∀ i, (s i).card = k) :
    Fintype.card (Faces s) = Fintype.card I * 2^k := by
  unfold Faces
  rw [Fintype.card_sigma,Finset.sum_const_nat,Finset.card_univ]
  intro i _
  rw [Fintype.card_coe,Finset.card_powerset,h i]

def profile (z : Faces s) := signed (s z.1) z.2.val

theorem active_iff (z : Faces s) (j : J) : profile s z j ≠ .idle ↔ j ∈ s z.1 := by
  by_cases h : j ∈ z.2.val
  · simp [profile,signed,h,Finset.mem_powerset.mp z.2.property h]
  · simp [profile,signed,h]

theorem reversed_iff (z : Faces s) (j : J) : profile s z j = .reverse ↔ j ∈ z.2.val := by
  by_cases h : j ∈ z.2.val <;> simp [profile,signed,h]
  split <;> decide

theorem profile_injective (hs : Function.Injective s) : Function.Injective (profile s) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have he : i = j := by
    apply hs
    ext k
    exact (active_iff s ⟨i,x⟩ k).symm.trans (by rw [h,active_iff])
  subst j
  congr 1
  apply Subtype.ext
  ext k
  exact (reversed_iff s ⟨i,x⟩ k).symm.trans (by rw [h,reversed_iff])

variable (B : Blocks J R) (F : Type*) [Field F] [Algebra F R] [Module.Finite F R]

theorem faces_bound [Fintype I] {n k : ℕ} (hn : (n : F) ≠ 0)
    (ha : ∀ j, B.a j ^ n = 1) (hs : Function.Injective s)
    (hk : ∀ i, (s i).card = k) (hm : ∀ i, B.Maximal (s i)) :
    Fintype.card I * 2^k ≤ finrank F R := by
  have he (z : Faces s) :
      ∃ x : R, x ≠ 0 ∧ ∀ j, Marked (B.a j) x (profile s z j) :=
    B.exists_signed (hm z.1) z.2.val (Finset.mem_powerset.mp z.2.property)
  choose v hv h using he
  rw [← card_faces s hk]
  exact signed_bound F hn B.a ha (profile s) (profile_injective s hs) v hv h

end Blocks
end GI.Abelian.Letters
