module

public import GITheory.Vector.Source.Atoms.Preimage
public import GITheory.Bound.Cost.Scale

@[expose] public section

/-!
# Total letters and the index of the two large-slot restrictions

The count of all slots may use the square of the ambient dimension.
A direct estimate of the factorial absorbs that square within the
advertised exponent for the two restrictions together.
-/

namespace GI.Vector.Source.Atoms

open Equiv

section Small

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] (B : Fin 4 → Finset Ω)
    (J : Subgroup (Perm Ω)) {d : ℕ}

theorem small_order (h : 2 ^ (letters B).card ≤ d+2) :
    Nat.card (formal B J) ≤ 2 ^ (1 + (Scales.mk d).r ^ 2) := by
  have hw : (letters B).card ≤ (Scales.mk d).r :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (h.trans (Nat.le_pow_clog (by decide) _))
  refine (order B J).trans ?_
  rw [pow_add,pow_one]
  refine Nat.mul_le_mul_left _ ((Nat.factorial_le_pow _).trans ?_)
  have h' := Nat.pow_le_pow_left (show (letters B).card ≤ 2 ^ (letters B).card from
    Nat.lt_two_pow_self.le) (letters B).card
  rw [← pow_mul,← pow_two] at h'
  exact h'.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hw 2))

theorem small_bound (h : 2 ^ (letters B).card ≤ d+2) :
    Nat.card (formal B J) ≤ 2 ^ (100000 * (Scales.mk d).r ^ 2) := by
  have hp : 0 < (Scales.mk d).r ^ 2 := Nat.pow_pos (Scales.mk d).r_pos
  exact (small_order B J h).trans (Nat.pow_le_pow_right (by decide) (by omega))

end Small

section Family

variable {I : Type} [Fintype I] {Ω : I → Type} [∀ i, DecidableEq (Ω i)]
    (B : ∀ i, Fin 4 → Finset (Ω i)) {h : I → ℕ} {m d : ℕ}

theorem total_letters (hb : ∀ i j, 2 ^ (B i j).card ≤ h i ^ 32)
    (hm : ∏ i, h i ≤ m) :
    2 ^ (∑ i, (letters (B i)).card) ≤ m ^ 128 := by
  rw [← Finset.prod_pow_eq_pow_sum]
  refine (Finset.prod_le_prod (fun i _ => letters_bound (B i) (h i) (hb i))).trans ?_
  rw [Finset.prod_pow]
  exact Nat.pow_le_pow_left hm _

theorem total_retained [∀ i, Fintype (Ω i)]
    (hb : ∀ i j, 2 ^ (B i j).card ≤ h i ^ 32) (hm : ∏ i, h i ≤ m) :
    2 ^ Fintype.card (Σ i, RetainedLetters (B i)) ≤ m ^ 128 := by
  rw [Fintype.card_sigma]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Finset.sum_le_sum fun i _ => retained_card (B i))).trans (total_letters B hb hm)

theorem large_count (hl : ∀ i, d+2 < 2 ^ (letters (B i)).card)
    (hb : ∀ i j, 2 ^ (B i j).card ≤ h i ^ 32) (hm : ∏ i, h i ≤ m) :
    (d+2) ^ Fintype.card I ≤ m ^ 128 := by
  have ht := Finset.prod_le_prod (s := Finset.univ) (fun i _ => (hl i).le)
  rw [Finset.prod_const,Finset.card_univ,Finset.prod_pow_eq_pow_sum] at ht
  exact ht.trans (total_letters B hb hm)

end Family

set_option exponentiation.threshold 1024 in
theorem large_fee {d m l : ℕ} (hl : 2 ^ l ≤ m ^ 2)
    (hlarge : (d+2) ^ l ≤ m ^ 128) (hm : Nat.log 2 m ≤ d ^ 5) :
    l.factorial * 2 ^ (70*l) ≤ m ^ 838 := by
  have hm' : m ≤ 2 ^ (d^5+1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hm))
  have hb := hl.trans (Nat.pow_le_pow_left hm' 2)
  rw [← pow_mul] at hb
  have h₀ := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hb
  have h₁ : d^5 ≤ (d+2)^5 := Nat.pow_le_pow_left (by omega) _
  have h₂ : 1 ≤ (d+2)^5 := Nat.one_le_pow _ _ (by omega)
  have h₃ : l ≤ (d+2)^5 * 2^2 := by omega
  have h₄ : l.factorial ≤ m^(128*5) * m^(2*2) := by
    refine (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left h₃ l).trans ?_)
    rw [mul_pow,← pow_mul,← pow_mul,mul_comm 5,mul_comm 2 l,pow_mul,pow_mul,
      pow_mul,pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hlarge _) (Nat.pow_le_pow_left hl _)
  have h₅ : 2^(70*l) ≤ m^(2*70) := by
    rw [mul_comm,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left hl _
  have hp : 0 < m := Nat.pos_of_ne_zero (by
    intro he
    rw [he,zero_pow (by decide)] at hl
    exact (Nat.pow_pos (by decide : 0 < 2)).not_ge hl)
  refine (Nat.mul_le_mul h₄ h₅).trans ?_
  rw [← pow_add,← pow_add]
  have hs : 128 * 5 + 2 * 2 + 2 * 70 ≤ 838 := by decide
  exact Nat.pow_le_pow_right hp hs

end GI.Vector.Source.Atoms
