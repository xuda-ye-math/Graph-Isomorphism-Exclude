module

public import GITheory.Group.Height.Outer.Geck.Weights.Basic
public import GITheory.Group.Height.Outer.Geck.Positive.Cone
public import Mathlib.LinearAlgebra.Matrix.CharP
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.GroupTheory.PGroup

@[expose] public section

/-!
# Strict height increase and unipotent groups

A nonzero entry of the n-th power of a strictly increasing matrix
requires a height increase of at least n. This gives nilpotence and
a uniform prime power annihilating the corresponding group elements.
-/

namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]

theorem increasing_pow {A : Matrix J J K} (d : J → ℤ)
    (ha : ∀ i j, A i j ≠ 0 → d j < d i) (n : ℕ) (i j : J) (h : (A ^ n) i j ≠ 0) :
    d j + n ≤ d i := by
  induction n generalizing i j with
  | zero =>
    by_cases hij : i = j
    · simp [hij]
    · exact (h (by simp [hij])).elim
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply] at h
    obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hk
    have := ih i k h₁
    have := ha k j h₂
    omega

theorem increasing_nilpotent {A : Matrix J J K} (d : J → ℤ)
    (ha : ∀ i j, A i j ≠ 0 → d j < d i) :
    A ^ (2 * (∑ i, (d i).natAbs) + 1) = 0 := by
  have hb (i : J) : (d i).natAbs ≤ ∑ k, (d k).natAbs :=
    Finset.single_le_sum (f := fun k => (d k).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  ext i j
  by_contra h
  have := increasing_pow d ha _ i j h
  have := hb i
  have := hb j
  omega

variable {p : ℕ} [Fact p.Prime] [CharP K p]

theorem increasing_p_power {A : Matrix J J K} (d : J → ℤ)
    (ha : ∀ i j, (A - 1) i j ≠ 0 → d j < d i) :
    A ^ p ^ (2 * (∑ i, (d i).natAbs) + 1) = 1 := by
  cases isEmpty_or_nonempty J with
  | inl _ => exact Subsingleton.elim _ _
  | inr _ =>
    let n := 2 * (∑ i, (d i).natAbs) + 1
    have hn : n ≤ p ^ n :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _)
    have hh := pow_eq_zero_of_le hn (increasing_nilpotent d ha)
    rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right _),one_pow,sub_eq_zero] at hh
    exact hh

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι]

theorem isPGroup_of_upper_map {G : Type*} [Group G]
    (f : G →* Rep b K) (hf : Function.Injective f)
    (h : ∀ g i j, (matrix (f g) - 1) i j ≠ 0 → height b (weight b j) < height b (weight b i)) :
    IsPGroup p G := by
  intro g
  have he (m : ℕ) : matrix (f (g ^ m)) = matrix (f g) ^ m := by
    induction m with
    | zero => rw [pow_zero,map_one,matrix_one,pow_zero]
    | succ m hm => rw [pow_succ,map_mul,matrix_mul,hm,pow_succ]
  refine ⟨2 * (∑ i, (height b (weight b i)).natAbs) + 1, hf (matrix_injective ?_)⟩
  rw [he,map_one,matrix_one]
  exact increasing_p_power (fun i => height b (weight b i)) (h g)

theorem isPGroup_of_upper {U : Subgroup (Rep b K)}
    (h : ∀ g ∈ U, ∀ i j, (matrix g - 1) i j ≠ 0 → height b (weight b j) < height b (weight b i)) :
    IsPGroup p U :=
  isPGroup_of_upper_map U.subtype U.subtype_injective (fun g => h _ g.property)

end GI.Geck.Bruhat
