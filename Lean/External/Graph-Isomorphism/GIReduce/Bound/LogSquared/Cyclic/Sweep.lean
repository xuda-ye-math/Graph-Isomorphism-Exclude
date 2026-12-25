module

public import GIReduce.Bound.LogSquared.Cyclic.Step

@[expose] public section

/-!
# Increasing exponents with one prime step per level

At j > 1 use m = j / minFac j. The invariant retains *all* earlier
comparisons, so in particular the degree-m comparison is available.
This permits a short affine action even when j itself is large.
-/

namespace GI.LogSquared.Cyclic
open GI.Faithful GI.FiniteAlgebra.Transport

variable {d n : ℕ} (t : TopQuestion d)

structure Stage (t : TopQuestion d) (n : ℕ) where
  data : t.Pairs
  exact_pairs (y : t.Source × t.Source) :
    y ∈ answers data.answer ↔
      y.1 ∈ t.left.solutions ∧ y.2 ∈ t.right.solutions ∧
      ∀ j, 0 < j → j ≤ n+1 → t.powerTarget j y.1 = t.powerTarget j y.2
  visits : data.visits ≤ n

def initial {r : t.plain.Reply} (hr : t.plain.Exact r) : Stage t 0 where
  data := t.recover r
  exact_pairs y := by
    rw [t.recover_exact hr]
    constructor
    · exact fun h => ⟨h.1,h.2.1,fun j hj hu => by
        obtain rfl : j = 1 := by omega
        exact h.2.2⟩
    · exact fun h => ⟨h.1,h.2.1,h.2.2 1 (by decide) (by decide)⟩
  visits := le_rfl

variable (B : Block)

def advance (u : Stage t n) (m p : ℕ) (hp : p.Prime) (he : m*p = n+2) :
    Stage t (n+1) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at he)
  have hl : m ≤ n+1 := by
    have h := Nat.mul_le_mul_left m hp.two_le
    omega
  have h : answers u.data.answer ⊆ aligned t m :=
    fun y hy => ((u.exact_pairs y).mp hy).2.2 m hm hl
  refine ⟨step B t m p hp u.data h,?_,(step_visits B t m p hp u.data h).trans
    (Nat.succ_le_succ u.visits)⟩
  intro y
  rw [step_exact,u.exact_pairs,he]
  constructor
  · rintro ⟨⟨hl,hr,hu⟩,hv⟩
    refine ⟨hl,hr,fun j hj hj' => ?_⟩
    rcases hj'.eq_or_lt with rfl|hlt
    · exact hv
    · exact hu j hj (by omega)
  · rintro ⟨hl,hr,hg⟩
    exact ⟨⟨hl,hr,fun j hj hj' => hg j hj (by omega)⟩,hg (n+2) (by omega) le_rfl⟩

variable {r : t.plain.Reply} (hr : t.plain.Exact r)

def sweep : (n : ℕ) → Stage t n
  | 0 => initial t hr
  | n+1 => advance t B (sweep n) ((n+2)/(n+2).minFac) (n+2).minFac
      (Nat.minFac_prime (by omega)) (Nat.div_mul_cancel (Nat.minFac_dvd _))

def finalPairs := (sweep t B hr t.J.degree).data

theorem full_pairs : answers (finalPairs t B hr).answer = answers t.tested.answer := by
  ext y
  rw [finalPairs,(sweep t B hr t.J.degree).exact_pairs,t.tested_iff,t.targets]

def finish := t.finishPairs (finalPairs t B hr)

theorem good : t.Good (finish t B hr) := by
  refine ⟨?_,fun _ he => t.finish_short _ he⟩
  change answers (t.finishPairs _) = _
  rw [t.finish_exact,full_pairs,t.projection]

theorem visits : (finalPairs t B hr).visits ≤ t.J.degree :=
  (sweep t B hr t.J.degree).visits

end GI.LogSquared.Cyclic
