module

public import GIReduce.Bound.LogSquared.Wide.Second
public import GIReduce.Bound.LogSquared.Project

@[expose] public section

/-!
# Local projection followed by at most one restricted diagonal

The projection may temporarily use the larger width parameter. The
only question leaving this routine already has the original parameter.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful
variable {G H : Type} [Group G] [Group H] {d D s q : ℕ}

variable {k N w a b : ℕ}

theorem transfer (hD : D ≤ (d+2)^w) :
    LogSquaredBudget a b N D ≤ LogSquaredBudget (a*(w+2)^2) b N d := by
  have hl : Nat.clog 2 (D+2) ≤ (w+2)*Nat.clog 2 (d+2) := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm,pow_mul]
    apply le_trans _ (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
    rw [pow_add]
    have hp : 1 ≤ (d+2)^w := Nat.one_le_pow _ _ (by omega)
    have hs := Nat.mul_le_mul_left ((d+2)^w) (Nat.pow_le_pow_left (by omega : 2 ≤ d+2) 2)
    omega
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)

abbrev AtDegree (d s : ℕ) := {x : Faithful.Input d // x.degree = s}
abbrev Reply (x : AtDegree d s) := x.val.Reply

variable (r : Short D) (h : Admissible r d)

def ask (z : r.topQuestion.Reply) (hz : r.topQuestion.Good z) :
    Query (Reply (d := d) (s := r.squareDegree)) r.Reply :=
  match z with
  | none => .done none
  | some v => .ask ⟨second r h v hz,rfl⟩ fun ans => .done (restore r h v hz ans)

variable (f : ∀ x : AtDegree d r.squareDegree, Reply x)
    (z : r.topQuestion.Reply) (hz : r.topQuestion.Good z)

theorem ask_good (hf : ∀ x ∈ (ask r h z hz).requests f, x.val.Good (f x)) :
    r.Good ((ask r h z hz).run f) := by
  cases z with
  | none => exact r.reject_good hz
  | some v => exact restore_good r h v hz _ (hf ⟨_,rfl⟩ List.mem_cons_self)

theorem ask_cost :
    (ask r h z hz).localCost f = 0 ∧ ((ask r h z hz).requests f).length ≤ 1 := by
  cases z <;> simp [ask,Query.localCost,Query.requests]

end GI.LogSquared.Wide
