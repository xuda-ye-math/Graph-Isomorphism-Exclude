module

public import GIE.Transport.Gram
public import GIE.Transport.Moments
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

/-!
# A common prime for all stages and both supports

The upper bound is independent of every column count. The integers used
to prove existence are absent from the search test.
-/

namespace GIE.Transport

open Finset Matrix

variable {ι : Type*} [Fintype ι]

def primeCap (v r stages : ℕ) := sieve (v^2 + 2*r^2*stages)

theorem simultaneous {m n : ι → Type*} [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
    (v r : ℕ) (A : ∀ i, Matrix (m i) (n i) ℤ)
    (ha : ∀ i, BinaryEntries (A i)) (hr : ∀ i, Fintype.card (m i) ≤ r) :
    ∃ p ≤ primeCap v r (Fintype.card ι), ∃ _ : Fact p.Prime, v < p ∧
      ∀ i, GramSafe (modMatrix (A i) p) := by
  classical
  choose D P hD hsize he using fun i => integer_certificate (A i) (ha i)
  let d := fun i => (D i).natAbs
  have hpos : 0 < ∏ i, d i := prod_pos fun i _ => Int.natAbs_pos.mpr (hD i)
  have bits : ∏ i, d i ≤ 2^(2*r^2*Fintype.card ι) := by
    calc
      _ ≤ ∏ _i : ι, 2^(2*r^2) := Finset.prod_le_prod fun i _ =>
        (hsize i).trans (Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hr i) 2)))
      _ = _ := by rw [prod_const,card_univ,← pow_mul]
  obtain ⟨p,le,pr,gt,good⟩ := large_prime v hpos bits
  have inst : Fact p.Prime := ⟨pr⟩
  exact ⟨p,le,inst,gt,fun i =>
    certificate_mod (he i) fun h => good (h.trans (dvd_prod_of_mem d (mem_univ i)))⟩

variable {I : Type*} [DecidableEq I]

def integerRows {J : Type*} (A : Family I) (f : J → Finset I) : Matrix A J ℤ :=
  .of fun a j => if f j ⊆ a.val then 1 else 0

theorem integer_binary {J : Type*} (A : Family I) (f : J → Finset I) :
    BinaryEntries (integerRows A f) := by
  intro i j
  simp only [integerRows, Matrix.of_apply]
  split <;> simp

theorem integer_mod {J : Type*} (A : Family I) (f : J → Finset I) (p : ℕ) [Fact p.Prime] :
    modMatrix (integerRows A f) p = rows (ZMod p) A f := by
  ext a j
  by_cases h : f j ⊆ a.val <;> simp [modMatrix,integerRows,rows,indicator,h]

theorem common_prime (v : ℕ) (A B : Family I) {J : ι → Type*}
    [∀ i, Fintype (J i)] (f : ∀ i, J i → Finset I) :
    ∃ p ≤ primeCap v (max A.card B.card) (2 * Fintype.card ι),
      ∃ _ : Fact p.Prime, v < p ∧
        ∀ i, GramSafe (rows (ZMod p) A (f i)) ∧ GramSafe (rows (ZMod p) B (f i)) := by
  let S : Bool × ι → Family I := fun x => if x.1 then A else B
  have hr (x : Bool × ι) : Fintype.card (S x) ≤ max A.card B.card := by
    rw [Fintype.card_coe]
    unfold S
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  obtain ⟨p,le,pr,gt,good⟩ := simultaneous (m := fun x => ↥(S x)) (n := fun x => J x.2)
    v (max A.card B.card) (fun x => integerRows (S x) (f x.2))
    (fun _ => integer_binary _ _) hr
  rw [Fintype.card_prod,Fintype.card_bool] at le
  refine ⟨p,le,pr,gt,fun i => ?_⟩
  rw [← integer_mod,← integer_mod]
  exact ⟨good (true,i),good (false,i)⟩

omit [DecidableEq I] in
theorem characteristic_safe [Fintype I] (H : Subgroup (Equiv.Perm I))
    {p : ℕ} (hp : Nat.Prime p) (h : Fintype.card I < p) :
    Nat.Coprime p (Nat.card H) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have h' := hd.trans H.card_subgroup_dvd_card
  rw [Nat.card_perm,Nat.card_eq_fintype_card,Nat.Prime.dvd_factorial hp] at h'
  exact h.not_ge h'

end GIE.Transport
