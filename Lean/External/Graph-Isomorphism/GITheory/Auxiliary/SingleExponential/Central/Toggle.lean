module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# Signed toggles on subsets of the natural letters

The row indexed by a subset has one nonzero entry. Its sign is the
product of the signs of the earlier bits. Toggling two different bits
reverses exactly one sign when their order is exchanged.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Clifford

variable {X F : Type*} [LinearOrder X] [Fintype X] [Field F]

abbrev Bits (X : Type*) := X → Bool

abbrev Square (X F : Type*) := Matrix (Bits X) (Bits X) F

omit [Fintype X] in
def toggle (i : X) (s : Bits X) : Bits X := fun j => if j = i then !s j else s j

section
omit [Fintype X]

@[simp] theorem toggle_same (i : X) (s : Bits X) : toggle i s i = !s i :=
  ite_eq_left rfl

theorem toggle_other {i j : X} (h : j ≠ i) (s : Bits X) : toggle i s j = s j :=
  ite_eq_right h

@[simp] theorem twice (i : X) (s : Bits X) : toggle i (toggle i s) = s := by
  funext j
  by_cases h : j = i <;> simp [h,toggle]

theorem exchange (i j : X) (s : Bits X) : toggle j (toggle i s) = toggle i (toggle j s) := by
  funext k
  unfold toggle
  split_ifs <;> rfl

end

def sign (F : Type*) [Field F] (b : Bool) : F := if b then -1 else 1

def weight (F : Type*) [Field F] (i : X) (s : Bits X) : F :=
  ∏ j ∈ Finset.univ.filter (· < i), sign F (s j)

theorem square (F : Type*) [Field F] (i : X) (s : Bits X) :
    weight F i s * weight F i s = 1 := by
  rw [weight,← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => by cases s j <;> simp [sign]

theorem after (F : Type*) [Field F] {i j : X} (h : i ≤ j) (s : Bits X) :
    weight F i (toggle j s) = weight F i s := by
  apply Finset.prod_congr rfl
  intro k hk
  rw [toggle_other (((Finset.mem_filter.mp hk).2.trans_le h).ne)]

theorem before (F : Type*) [Field F] {i j : X} (h : j < i) (s : Bits X) :
    weight F i (toggle j s) = -weight F i s := by
  let l := Finset.univ.filter (· < i)
  have hj : j ∈ l := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  have hrest : ∏ k ∈ l.erase j, sign F (toggle j s k) = ∏ k ∈ l.erase j, sign F (s k) := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [toggle_other (Finset.mem_erase.mp hk).1]
  have hs : sign F (toggle j s j) = -sign F (s j) := by
    rw [toggle_same]
    cases s j <;> simp [sign]
  rw [weight,weight,← Finset.mul_prod_erase l _ hj,← Finset.mul_prod_erase l _ hj,
    hs,hrest,neg_mul]

def e (F : Type*) [Field F] (i : X) : Square X F :=
  Matrix.of fun s t => if toggle i s = t then weight F i s else 0

theorem row (i : X) (A : Square X F) (s t : Bits X) :
    (e F i * A) s t = weight F i s * A (toggle i s) t := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (toggle i s)]
  · simp [e]
  · intro u _ hu
    simp [e,hu.symm]
  · exact fun h => False.elim (h (Finset.mem_univ _))

theorem involution (F : Type*) [Field F] (i : X) : e F i * e F i = 1 := by
  ext s t
  rw [row,Matrix.one_apply]
  simp only [e,Matrix.of_apply,twice,after F le_rfl]
  split <;> simp only [square,mul_zero]

theorem anticommute_of_lt (F : Type*) [Field F] {i j : X} (h : i < j) :
    e F i * e F j = -(e F j * e F i) := by
  ext s t
  rw [Matrix.neg_apply,row,row]
  simp only [e,Matrix.of_apply,before F h,after F h.le,exchange i j]
  split
  · rw [mul_neg,mul_comm]
  · rw [mul_zero,mul_zero,neg_zero]

theorem anticommute (F : Type*) [Field F] {i j : X} (h : i ≠ j) :
    e F i * e F j = -(e F j * e F i) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact anticommute_of_lt F h
  rw [anticommute_of_lt F h,neg_neg]

end GI.Auxiliary.SingleExponential.Central.Clifford
