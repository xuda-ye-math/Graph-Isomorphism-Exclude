module

public import GITheory.FPT.Ledger
public import GIReduce.Abelian.Preliminary.Allowance

@[expose] public section

/-!
# Separate fourth powers for two ordinary children

Matching has no recursive charge. Both the ordinary comparison and
the test on a paired coset may create children of mass up to the same
bound. Each occurs at most once, including after an unsuccessful reply.
-/

namespace GI.Abelian.Preliminary.Stage

variable {H P U : Type} {l : List (Stage H P U)}

def pairedCharge (a : ℕ) : Stage H P U → ℕ
  | .matching _ => 0
  | .ordinary _ => a
  | .centers _ => a

theorem Schedule.paired_sum (s : Schedule l) (a : ℕ) :
    (l.map (fun i => (i.pairedCharge a : ℝ)^4)).sum ≤ (a:ℝ)^4 + (a:ℝ)^4 := by
  cases s <;> simp [pairedCharge]

private theorem flatten {J : Type*} (children : Stage H P U → List J) (cost : J → ℝ)
    {a : ℕ} (bound : ∀ i ∈ l, ((children i).map cost).sum ≤ (i.pairedCharge a : ℝ)^4) :
    ((l.flatMap children).map cost).sum ≤ (l.map (fun i => (i.pairedCharge a : ℝ)^4)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact add_le_add (bound _ List.mem_cons_self)
      (ih fun j hj => bound _ (List.mem_cons_of_mem _ hj))

/-- The ledger works for arbitrary child lists. No assertion about the
answers of the stages is necessary to pay for those lists. -/
theorem Schedule.paired_fourth (s : Schedule l) {J : Type*}
    (children : Stage H P U → List J) (cost : J → ℝ) {a : ℕ} {m : ℝ}
    (bound : ∀ i ∈ l, ((children i).map cost).sum ≤ (i.pairedCharge a : ℝ)^4)
    (ha : (a : ℝ) ≤ GI.CFSG.Scale.ledger * m) :
    ((l.flatMap children).map cost).sum ≤ 2^GI.CFSG.Scale.branchBits * m^4 := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg a) ha 4
  apply ((flatten children cost bound).trans (s.paired_sum a)).trans
  apply (add_le_add h h).trans
  rw [mul_pow, ← add_mul]
  have hc : GI.CFSG.Scale.ledger^4 + GI.CFSG.Scale.ledger^4 ≤ 2^GI.CFSG.Scale.branchBits := by
    rw [← GI.CFSG.Scale.ledger_fourth, ← two_mul]
    exact Nat.mul_le_mul_right _ (by decide : 2 ≤ 8)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

end GI.Abelian.Preliminary.Stage
