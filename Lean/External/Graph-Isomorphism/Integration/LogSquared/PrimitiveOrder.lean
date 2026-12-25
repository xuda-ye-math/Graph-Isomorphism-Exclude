module
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Data.Nat.Log
import Workspace.Degree.MarotiFacts
import Integration.LogSquared.JohnsonLetters
import Mathlib.Tactic.Ring

/-! # The order estimate used for the ordered-tuple orbit in the exclusion argument -/

set_option autoImplicit false
namespace GI.LogSquared

open MulAction Equiv

private theorem small {n z : ℕ} (hn : 2 ≤ n)
    (h : z ≤ n^7 ∨ z ≤ n^(1 + Nat.log 2 n)) :
    z ≤ 2^(14 * (Nat.log 2 n)^2) := by
  let L := Nat.log 2 n
  have hl : 1 ≤ L := Nat.log_pos (by decide) hn
  have aux (b : ℕ) (hb : b ≤ 7*L) : n^b ≤ 2^(14 * L^2) := by
    refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le b).trans ?_
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    calc
      (L+1)*b ≤ (2*L)*(7*L) := Nat.mul_le_mul (by omega) hb
      _ = 14 * L^2 := by ring
  exact h.elim (fun h' => h'.trans (aux 7 (by omega)))
    (fun h' => h'.trans (aux (1+L) (by omega)))

/-- At least two letters and no alternating subgroup. The bound uses
the floor of the binary logarithm and covers the Mathieu exceptions. -/
public theorem double_order {α : Type} [Fintype α] [DecidableEq α]
    (P : Subgroup (Perm α)) (hn : 2 ≤ Nat.card α)
    (two : IsMultiplyPretransitive P α 2)
    (missing : ¬ alternatingGroup α ≤ P) :
    Nat.card P ≤ 2^(14 * (Nat.log 2 (Nat.card α))^2) := by
  have : Nontrivial α := Finite.one_lt_card_iff_nontrivial.mp hn
  rcases Degree.marotiFull P (isPreprimitive_of_is_two_pretransitive two) with
    ⟨m,k,r,e,_,hk,hkq,hr,str⟩ | ⟨h,_⟩ | h
  · exact (missing (GI.Verification.Johnson.alternating str two hk hkq hr)).elim
  · exact small hn (Or.inl h)
  · exact small hn (Or.inr h.le)

end GI.LogSquared
