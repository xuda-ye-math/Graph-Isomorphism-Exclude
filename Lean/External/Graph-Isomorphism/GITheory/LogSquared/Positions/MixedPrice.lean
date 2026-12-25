module

public import GITheory.LogSquared.Positions.MixedControl

@[expose] public section

/-!
# The enlarged light batch still fits one scalar transport layer
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Mixed

def level (u : ℕ) := 2 * Nat.clog 2 (u+2)
def extra := 96 * 2^65

theorem eighth (u : ℕ) : Nat.clog 2 (u+2) ^ 8 ≤ 2^65 * (u+2) := by
  have h := Binary.polynomial_le (Nat.clog 2 (u+2)) 8
  refine (Nat.pow_le_pow_left (Nat.le_succ _) 8).trans (h.trans ?_)
  have hp := Binary.pow_clog_le (show 1 < u+2 by omega)
  exact (Nat.mul_le_mul_left _ hp).trans_eq (by rw [← mul_assoc]; rfl)

theorem rounded (r u : ℕ) :
    limit r (level u) * ((level u)^2 + level u) ≤ extra*(r^2 + (u+2)) := by
  let k := Nat.clog 2 (u+2)
  have hs : level u ≤ (level u)^2 := Nat.le_self_pow (by decide) _
  have h : r*k^4 ≤ r^2+k^8 := by
    rw [show k^8 = (k^4)^2 by ring]
    rcases le_total r (k^4) with he|he
    · exact (Nat.mul_le_mul_right _ he).trans (by rw [pow_two (k^4)]; omega)
    exact (Nat.mul_le_mul_left _ he).trans (by rw [pow_two r]; omega)
  calc
    _ ≤ limit r (level u) * ((level u)^2 + (level u)^2) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left hs _)
    _ = 96*(r*k^4) := by unfold level limit; dsimp [k]; ring
    _ ≤ 96*(r^2+k^8) := Nat.mul_le_mul_left _ h
    _ ≤ 96*(2^65*r^2 + 2^65*(u+2)) := Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.le_mul_of_pos_left _ (by decide)) (eighth u))
    _ = _ := by unfold extra; ring

theorem inputs {u w m : ℕ} (hu : m ≤ u) (hw : w ≤ Nat.clog 2 (u+2)) :
    m * 2^w ≤ 2^(level u) ∧ m ≤ 2^(level u ^ 2) ∧ 2^(w^2) ≤ 2^(level u ^ 2) := by
  have hm := hu.trans ((Nat.le_add_right u 2).trans (Nat.le_pow_clog (by decide : 1 < 2) _))
  have hl : Nat.clog 2 (u+2) ≤ level u := Nat.le_mul_of_pos_left _ (by decide)
  refine ⟨?_,hm.trans (Nat.pow_le_pow_right (by decide)
    (hl.trans (Nat.le_self_pow (by decide) _))),
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (hw.trans hl) _)⟩
  rw [level,two_mul,pow_add]
  exact Nat.mul_le_mul hm (Nat.pow_le_pow_right (by decide) hw)

end Mixed

end GI.LogSquared.Positions
end

