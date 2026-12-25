module

public import GIReduce.Algebra.Finite.Nonunit.Rows

@[expose] public section

/-!
# A bounded search for the first nonzero twist

A scan to n uses at most n homogeneous linear systems. The first
solution comes with minimality for every smaller positive exponent.
-/

namespace GI.FiniteAlgebra.Nonunit

open Module

variable {K L B : Type*} [Field K] [Field L] [Algebra K L] [Ring B] [Algebra K B]
  (φ : L →ₐ[K] B)
  [DecidableEq K] (a : Coordinates K B) (c : Coordinates K L)

def scan (q : ℕ) : ℕ → Option (ℕ × B)
  | 0 => none
  | n+1 =>
    match scan q n with
    | some z => some z
    | none => (witness a (rows φ a c q (n+1))).map (fun y => (n+1,y))

def First (i : ℕ) (x : B) : Prop :=
  0 < i ∧ x ≠ 0 ∧ Twist φ i x ∧ ∀ j, 0 < j → j < i → ¬ Active φ j

variable [Finite K] {q : ℕ} (hq : q = Nat.card K)

include hq in
theorem scan_correct (n : ℕ) :
    match scan φ a c q n with
    | none => ∀ j, 0 < j → j ≤ n → ¬ Active φ j
    | some z => z.1 ≤ n ∧ First φ z.1 z.2 := by
  induction n with
  | zero =>
    rw [scan]
    exact fun j hj hu => (Nat.not_le_of_lt hj hu).elim
  | succ n ih =>
    rw [scan]
    cases h : scan φ a c q n with
    | some z =>
      rw [h] at ih
      exact ⟨Nat.le_succ_of_le ih.1,ih.2⟩
    | none =>
      rw [h] at ih
      cases he : witness a (rows φ a c q (n+1)) with
      | some y =>
        obtain ⟨hy,hn⟩ := witness_some a he
        exact ⟨le_rfl,Nat.succ_pos n,hn,(rows_spec φ a c hq _ _).mp (row_mem hy),
          fun j hj hu => ih j hj (Nat.le_of_lt_succ hu)⟩
      | none =>
        intro j hj hu
        rcases Nat.eq_or_lt_of_le hu with rfl|hl
        · rintro ⟨x,hx,ht⟩
          have hm := (rows_spec φ a c hq _ _).mpr ht
          rw [witness_none a he,Submodule.mem_bot] at hm
          exact hx hm
        exact ih j hj (Nat.le_of_lt_succ hl)

include hq in
theorem scan_full [Finite L] {e : ℕ} (he : e = finrank K L)
    (hm : Maximal φ) (hp : ¬Function.Surjective φ) :
    let z := (scan φ a c q (e-1)).getD (0,0)
    z.1 < e ∧ First φ z.1 z.2 := by
  have hc := scan_correct φ a c hq (e-1)
  have hn : 0 < e := he.symm ▸ finrank_pos
  cases hs : scan φ a c q (e-1) with
  | some z =>
    rw [hs] at hc
    exact ⟨Nat.lt_of_le_of_lt hc.1 (Nat.sub_lt hn one_pos),hc.2⟩
  | none =>
    rw [hs] at hc
    obtain ⟨i,hi,hu,hv⟩ := active φ hm hp
    exact (hc i hi (by omega) hv).elim

end GI.FiniteAlgebra.Nonunit
