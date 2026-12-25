module

public import GITheory.Bound.Enumeration.Scale
public import GITheory.Bound.Intersection.TwoPass
public import GITheory.Bound.Intersection.Recurrence

@[expose] public section

/-!
# Faithful descent with separate local work

The degree of a candidate uses the compact cover bounds in both passes.
On a failed fourth-power test the small-domain algorithm receives a degree
bounded by a fixed power of the request scale. Successful tests pay the
whole branching factor from the polynomial in the parent degree.
-/

namespace GI.Enumeration

open GI.Faithful

variable {d a b e k s v : ℕ}

theorem threshold_iff (d s : ℕ) :
    logSize s ≤ (Scales.mk d).r ^ 2 ↔ s + 2 ≤ requestScale d :=
  Nat.clog_le_iff_le_pow (by decide)

theorem rejected_limit (hs : 1 < s) (hp : requestScale d < s + 2)
    (hc : Candidate (Scales.mk d) a b s v) (h : route (requestScale d) s v ≠ .recurse) :
    v ≤ requestScale d ^ (fallbackPower a b + 1) := by
  have hf : s ^ 3 < v ^ 4 :=
    Nat.lt_of_not_ge fun he => h (recurse_iff.mpr ⟨hs, hp, he⟩)
  exact (direct_degree_bound hc (direct_iff.mpr ⟨hs, hp, hf⟩)).trans
    (Nat.pow_le_pow_right (request_pos d) (Nat.le_succ _))

/-- No parent with an accepted child is below the stopping threshold. -/
theorem machine_branches {t : Tree} (h : t.Branches (requestScale d) a b) :
    t.Branches (requestScale d) 0 (a + b) := by
  induction t with
  | node s w n f ih =>
    rw [Tree.Branches] at h ⊢
    refine ⟨?_, fun i => ⟨(h.2 i).1, ih i (h.2 i).2⟩⟩
    by_cases hn : n = 0
    · rw [hn]
      exact Nat.zero_le _
    have hp := (recurse_iff.mp (h.2 ⟨0, Nat.pos_of_ne_zero hn⟩).1).2.1
    rw [Nat.pow_zero, Nat.one_mul, Nat.pow_add]
    exact h.1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp.le _))

theorem tree_cost {t : Tree} (h : t.Branches (requestScale d) a b)
    (hl : t.Local (workScale d ^ e) k) :
    t.cost ≤ EnumerationBudget 1 e (k + 1 + 4 * (2 * (a + b))) t.degree d := by
  rw [EnumerationBudget, Nat.one_mul, Nat.mul_comm e (degreeExponent d), Nat.pow_mul]
  exact Tree.cost_le h hl

end GI.Enumeration
