module

public import GIReduce.LogSquared.Positions.TreeDualImagePower

@[expose] public section

/-!
# A common Frobenius period for roots of powers in the ground field
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear

variable {E : Type} [Field E] {q m p : ℕ}

/-- Iterate one Frobenius step which multiplies a root by a fixed unit. -/
theorem orbit_power {x y : E} (hx : x^q = x*y) (hy : y^q = y) (n : ℕ) :
    x^(q^n) = x*y^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ q,pow_mul,ih,mul_pow,hx,← pow_mul,Nat.mul_comm n,pow_mul,hy,
      pow_succ' y,mul_assoc]

theorem unit_fixed (hq : 0 < q) (hc : q.Coprime m) {y : E} (hy : y^m = 1) :
    y^(q^m.totient) = y := by
  obtain ⟨u,hu⟩ := (Nat.ModEq.pow_totient hc).symm.dvd'
  have hp : 1 ≤ q^m.totient := pow_pos hq _
  have he : q^m.totient = m*u + 1 := by omega
  rw [he,pow_succ,pow_mul,hy,one_pow,one_mul]

theorem root_period [Fact p.Prime] [CharP E p] {e : ℕ} (hq : 0 < q)
    (hc : q.Coprime m) {x : E} (hx : x ≠ 0)
    (he : (x^(p^e*m))^(q^m.totient) = x^(p^e*m)) :
    x^(q^(m.totient*m)) = x := by
  let y := x^(q^m.totient)/x
  have hy : y^m = 1 := by
    apply iterateFrobenius_inj E p e
    rw [iterateFrobenius_def,iterateFrobenius_def,one_pow,← pow_mul,Nat.mul_comm m]
    dsimp [y]
    rw [div_pow,← pow_mul,Nat.mul_comm (q^m.totient),pow_mul x (p^e*m),he,
      div_self (pow_ne_zero _ hx)]
  have ha : x^(q^m.totient) = x*y := (mul_div_cancel₀ _ hx).symm
  rw [pow_mul,orbit_power ha (unit_fixed hq hc hy),hy,mul_one]

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

