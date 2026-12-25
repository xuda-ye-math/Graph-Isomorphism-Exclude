module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas

@[expose] public section

/-!
# Simple coroot minors

Any common divisor of the two-row minors for the simple coroots
also divides the minor on the two coroots indexed by the rows.
For independent roots this last minor is between one and four.
-/

namespace GI.Geck.Bruhat.Mixed

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} (b : P.Base)

theorem extend_dvd {d : ℤ} (f : N →ₗ[ℤ] ℤ)
    (h : ∀ k : b.support, d ∣ f (P.coroot k)) (x : ι) :
    d ∣ f (P.coroot x) := by
  have hmem := b.coroot_mem_span_int x
  generalize P.coroot x = v at hmem ⊢
  induction hmem using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k,hk,rfl⟩ := hy
    exact h ⟨k,hk⟩
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact dvd_add hy hz
  | smul a y _ hy =>
    rw [map_smul,smul_eq_mul]
    exact dvd_mul_of_dvd_right hy a

theorem minor_dvd {d : ℤ} (i j : ι)
    (h : ∀ k l : b.support,
      d ∣ P.pairing i k * P.pairing j l - P.pairing j k * P.pairing i l) :
    d ∣ 4 - P.coxeterWeight i j := by
  have h₁ (k : b.support) : d ∣ P.pairing i k * P.pairing j j -
      P.pairing j k * P.pairing i j := by
    let f := P.pairing i k • P.root' j - P.pairing j k • P.root' i
    exact extend_dvd b f (h k) j
  let g := P.pairing j j • P.root' i - P.pairing i j • P.root' j
  have h₂ : d ∣ g (P.coroot i) := by
    apply extend_dvd b
    intro k
    change d ∣ P.pairing j j * P.pairing i k - P.pairing i j * P.pairing j k
    rw [mul_comm,mul_comm (P.pairing i j)]
    exact h₁ k
  change d ∣ P.pairing j j * P.pairing i i - P.pairing i j * P.pairing j i at h₂
  norm_num [coxeterWeight] at h₂ ⊢
  exact h₂

variable [Finite ι] [P.IsReduced]

omit b in
theorem minor_bounds (i j : ι) (hij : i ≠ j) (hn : P.root i ≠ -P.root j) :
    1 ≤ 4 - P.coxeterWeight i j ∧ 4 - P.coxeterWeight i j ≤ 4 := by
  have : Module.IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  have hs := P.coxeterWeightIn_mem_set_of_isCrystallographic i j
  have h := P.coxeterWeightIn_ne_four ℤ hij hn
  have he : P.coxeterWeightIn ℤ i j = P.coxeterWeight i j := P.algebraMap_coxeterWeightIn ℤ i j
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs
  omega

theorem minor_not_dvd (i j : ι) (hij : i ≠ j) (hn : P.root i ≠ -P.root j)
    {d : ℕ} (hd : 4 < d) : ∃ k l : b.support,
      ¬ (d : ℤ) ∣ P.pairing i k * P.pairing j l - P.pairing j k * P.pairing i l := by
  by_contra! h
  have hdvd := Int.natCast_dvd.mp (minor_dvd b i j h)
  obtain ⟨hl,hu⟩ := minor_bounds i j hij hn
  have := Nat.le_of_dvd (by omega) hdvd
  omega

end GI.Geck.Bruhat.Mixed
