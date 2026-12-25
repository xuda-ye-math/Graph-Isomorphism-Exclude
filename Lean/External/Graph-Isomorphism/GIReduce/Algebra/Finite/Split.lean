module

public import GITheory.Algebra.Finite.Splitting

@[expose] public section

/-!
# Separating the field factors from a Frobenius basis

The algorithm uses neither a product isomorphism nor a list of prime-field
assignments to the whole basis. At each step it tries the `p` possible
scalar values against each surviving piece and discards zero. The invariant
bounds the number of surviving pieces by the number of factors at every step.
-/

namespace GI.FiniteAlgebra

open Module

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    [DecidableEq A] {J : Type*}

/-- The loop receives the vectors themselves, without any coordinates in
the unknown product representation. -/
def separate (v : J → A) : List J → Finset A
  | [] => ({1} : Finset A).erase 0
  | t :: ts =>
    ((separate v ts).biUnion fun y =>
      Finset.univ.image fun c : ZMod p => cut p (v t) c * y).erase 0

variable {ι : Type*} {E : ι → Type*} [∀ i, Field (E i)] [∀ i, Algebra (ZMod p) (E i)]
  (φ : A ≃ₐ[ZMod p] (∀ i, E i)) (b : Basis J (ZMod p) (fixedSpace p A))

/-- An invariant used only in the proof. A cell groups the indices having
the same values as `i` on the processed basis vectors. -/
noncomputable def cell (s : Finset J) (i : ι) : A :=
  ∏ t ∈ s, cut p (b t).val (fixedCoords φ (b t) i)

omit [DecidableEq A] in
theorem cell_self (s : Finset J) (i : ι) : φ (cell φ b s i) i = 1 := by
  rw [cell, map_prod, Finset.prod_apply]
  simp [cut_apply]

omit [DecidableEq A] in
theorem cell_ne_zero (s : Finset J) (i : ι) : cell φ b s i ≠ 0 := by
  intro e
  have h := cell_self φ b s i
  rw [e, map_zero, Pi.zero_apply] at h
  exact zero_ne_one h

omit [DecidableEq A] in
theorem cell_of_nonzero (s : Finset J) (i j : ι) (h : φ (cell φ b s i) j ≠ 0) :
    cell φ b s i = cell φ b s j := by
  rw [cell, map_prod, Finset.prod_apply] at h
  apply Finset.prod_congr rfl
  intro t ht
  have e : fixedCoords φ (b t) j = fixedCoords φ (b t) i := by
    by_contra he
    exact h (Finset.prod_eq_zero ht (by rw [cut_apply]; simp [he]))
  rw [e]

variable [DecidableEq J]

theorem separate_exact (xs : List J) (hx : xs.Nodup) (z : A) :
    z ∈ separate (p := p) (fun t => (b t).val) xs ↔ ∃ i, cell φ b xs.toFinset i = z := by
  induction xs generalizing z with
  | nil =>
    rw [separate, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl⟩
      obtain ⟨i, _⟩ := Function.ne_iff.mp (φ.injective.ne hne)
      exact ⟨i, by simp [cell]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨cell_ne_zero _ _ _ _, by simp [cell]⟩
  | cons t ts ih =>
    obtain ⟨ht, hts⟩ := List.nodup_cons.mp hx
    have ht' : t ∉ ts.toFinset := by simpa using ht
    have step (i : ι) : cell φ b (t :: ts).toFinset i =
        cut p (b t).val (fixedCoords φ (b t) i) * cell φ b ts.toFinset i := by
      rw [cell, List.toFinset_cons, Finset.prod_insert ht']
      rfl
    rw [separate, Finset.mem_erase, Finset.mem_biUnion]
    constructor
    · rintro ⟨hne, y, hy, hz⟩
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨i, rfl⟩ := (ih hts y).mp hy
      obtain ⟨j, hj⟩ := Function.ne_iff.mp (φ.injective.ne hne)
      rw [map_mul, map_zero, Pi.mul_apply, Pi.zero_apply, cut_apply] at hj
      have he : fixedCoords φ (b t) j = c := by
        by_contra h
        simp [h] at hj
      have hn : φ (cell φ b ts.toFinset i) j ≠ 0 := right_ne_zero_of_mul hj
      exact ⟨j, by rw [step, he, cell_of_nonzero φ b _ i j hn]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨cell_ne_zero _ _ _ _, cell φ b ts.toFinset i, (ih hts _).mpr ⟨i, rfl⟩,
        Finset.mem_image.mpr ⟨_, Finset.mem_univ _, (step i).symm⟩⟩

include φ in
theorem separate_count [Fintype ι] (xs : List J) (hx : xs.Nodup) :
    (separate (p := p) (fun t => (b t).val) xs).card ≤ Fintype.card ι := by
  have e : separate (p := p) (fun t => (b t).val) xs =
      Finset.univ.image (cell φ b xs.toFinset) := by
    ext z
    rw [separate_exact φ b xs hx, Finset.mem_image]
    simp
  rw [e]
  exact Finset.card_image_le

theorem separate_complete [Fintype J] [DecidableEq ι] (xs : List J)
    (hx : xs.Nodup) (hall : ∀ t, t ∈ xs) (z : A) :
    z ∈ separate (p := p) (fun t => (b t).val) xs ↔ ∃ i, φ z = Pi.single i 1 := by
  have hu : xs.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun i => List.mem_toFinset.mpr (hall i)
  rw [separate_exact φ b xs hx, hu]
  refine exists_congr fun i => ?_
  rw [← φ.injective.eq_iff, cell, basis_product]
  exact eq_comm

end GI.FiniteAlgebra
