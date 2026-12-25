module

public import GITheory.Group.Height.Alignment.Compare

@[expose] public section

/-!
# Exact arithmetic for the first marking rule

The original maximum is the logarithm of the largest integer weight,
padding with one. Raising the two weights to the 32nd power tests the
strict first-stage inequality by an integer comparison.
-/

namespace GI.Height.Alignment

def mark (p j m : ℕ) : Bool := decide (0 < m ∧ p^32 < 2 * (weight j m)^32)

variable {p n : ℕ}

theorem compare_mark (hp : 0 < p) (hn : 0 < n) :
    p^32 < 2*n^32 ↔ Real.logb 2 p < Real.logb 2 n + 1/32 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Nat.cast_lt (α := ℝ),Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    ← Real.logb_lt_logb_iff (show (1 : ℝ) < 2 by norm_num) (by positivity) (by positivity),
    Real.logb_mul (by norm_num) (by positivity),Real.logb_pow,Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]
  norm_num
  constructor <;> intro h <;> linarith

theorem mark_iff {A : Type} [Group A] [Finite A] (hp : 0 < p) {Φ : ℝ}
    (hΦ : Real.logb 2 p = Φ) :
    mark p (height A) (mass A) = true ↔ Marked A Φ := by
  rw [mark,decide_eq_true_eq,compare_mark hp (weight_pos _ _),log_weight,hΦ,Marked]
  apply and_congr_left'
  exact ⟨fun h => not_subsingleton_iff_nontrivial.mp fun _ => h.ne' (mass.zero A),
    fun _ => mass.pos A⟩

theorem mark_bits (j m : ℕ) :
    2*(weight j m)^32 < 2^(1 + (j + (Nat.log 2 m + 1))*32) := by
  rw [pow_add,pow_one,pow_mul]
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (weight_bits j m) (by decide)) (by decide)

variable {I : Type} [Fintype I]

def maximumWeight (j m : I → ℕ) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty fun a : Option I => a.elim 1 fun i => weight (j i) (m i)

theorem maximumWeight_pos (j m : I → ℕ) : 0 < maximumWeight j m :=
  Nat.zero_lt_one.trans_le (Finset.le_sup'
    (fun a : Option I => a.elim 1 fun i => weight (j i) (m i)) (Finset.mem_univ none))

theorem log_maximumWeight (A : I → Type) [∀ i, Group (A i)] [∀ i, Finite (A i)] :
    Real.logb 2 (maximumWeight (fun i => height (A i)) (fun i => mass (A i))) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun a : Option I => a.elim 0 fun i => potential (A i)) := by
  let f := fun a : Option I => a.elim 1 fun i => weight (height (A i)) (mass (A i))
  let g := fun a : Option I => a.elim 0 fun i => potential (A i)
  have he (a : Option I) : Real.logb 2 (f a) = g a := by
    cases a with
    | none => simp [f,g]
    | some i => exact log_weight (A i)
  have hp (a : Option I) : (0 : ℝ) < f a := by
    have h : 0 < f a := by cases a with
      | none => exact Nat.zero_lt_one
      | some i => exact weight_pos _ _
    exact_mod_cast h
  change Real.logb 2 ((Finset.univ.sup' Finset.univ_nonempty f : ℕ) : ℝ) =
    Finset.univ.sup' Finset.univ_nonempty g
  obtain ⟨a,ha,hm⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  rw [hm]
  apply le_antisymm
  · rw [he]
    exact Finset.le_sup' _ ha
  apply Finset.sup'_le
  intro b hb
  rw [← he]
  exact Real.logb_le_logb_of_le (by norm_num) (hp b)
    (Nat.cast_le.mpr ((Finset.le_sup' f hb).trans hm.le))

end GI.Height.Alignment
