module

public import GIE.Integration.Race

@[expose] public section

/-! # A three-halves exponent when the inputs share a sufficiently cheap choice -/

noncomputable section
namespace GIE.Parameters

open GI GIE.Anchors

def log (n : ℕ) := Nat.clog 2 (n+2)
def scale (d : ℕ) := Nat.sqrt (log d ^ 3) + 1

theorem scale_bounds (d : ℕ) : log d ^ 3 ≤ scale d ^ 2 ∧ scale d ^ 2 ≤ 4 * log d ^ 3 := by
  let e := log d ^ 3
  have v : 1 ≤ e := Nat.one_le_pow _ _ (Threshold.log_positive d)
  have w := Nat.lt_succ_sqrt e
  have l : 1 ≤ Nat.sqrt e := by
    by_contra! h
    rw [show Nat.sqrt e = 0 by omega] at w
    omega
  refine ⟨by rw [sq]; exact w.le,?_⟩
  calc
    scale d ^ 2 ≤ (2 * Nat.sqrt e)^2 :=
      Nat.pow_le_pow_left (show Nat.sqrt e + 1 ≤ _ by omega) 2
    _ = 4 * (Nat.sqrt e * Nat.sqrt e) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 4 (Nat.sqrt_le e)

theorem absorb (n : ℕ) : 2^log n ≤ (n+2)^2 := by
  have e : 1 ≤ log n := Threshold.log_positive n
  have h : 2^(log n - 1) < n + 2 := Nat.pow_pred_clog_lt_self 2 (x := n+2) (by omega)
  calc
    _ = 2^(log n - 1) * 2 := by rw [← pow_succ,Nat.sub_add_cancel e]
    _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul h.le (by omega)

variable {d n t k u v : ℕ}

/-- The fourth-power form avoids real exponents and arbitrary rounding
of the three-quarters power in the hypothesis. -/
theorem cheaper (a c : ℕ) (first : log t ^ 4 ≤ u^2 * log d ^ 3)
    (second : k * log n ≤ v * (scale d + log n)) :
    budget a c n t k ≤ 2^(a*(u+v)*scale d) * (n+2)^(2*(a*v)+c) := by
  have l : log t ^ 2 ≤ u * scale d := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
    rw [← pow_mul,mul_pow]
    exact first.trans (Nat.mul_le_mul_left _ (scale_bounds d).1)
  have s : score n t k ≤ (u+v)*scale d + v*log n := by
    rw [Nat.add_mul,add_assoc,← Nat.mul_add]
    exact Nat.add_le_add l second
  calc
    _ ≤ 2^(a*((u+v)*scale d + v*log n)) * (n+2)^c :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ s))
    _ = 2^(a*(u+v)*scale d) * ((2^log n)^(a*v) * (n+2)^c) := by
      rw [Nat.mul_add,pow_add,← Nat.mul_assoc,← pow_mul,Nat.mul_comm (log n)]
      simp only [mul_assoc]
    _ ≤ _ := by
      rw [pow_add (n+2),pow_mul (n+2)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (absorb n) _))

theorem saving {p : RAM.Program} {a c r s b : ℕ} {G : SimpleGraph (Fin r)}
    {H : SimpleGraph (Fin s)} {w : Bits} (q : RaceBound p a c) (h : PairEncoding G H w)
    (choice : Successful G H t b k) (first : log t ^ 4 ≤ u^2 * log (degree G H) ^ 3)
    (second : k * log (max r s) ≤ v * (scale (degree G H) + log (max r s))) :
    GIE.FullAnswers p G H w (2^(a*(u+v)*scale (degree G H)) * (max r s+2)^(2*(a*v)+c)) := by
  obtain ⟨z,e,_,m⟩ := q r s G H w h
  exact ⟨z,e,(m _ _ _ choice).mono (cheaper a c first second)⟩

end GIE.Parameters
