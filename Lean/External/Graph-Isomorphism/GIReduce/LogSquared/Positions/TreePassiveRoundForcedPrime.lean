module

public import GIReduce.LogSquared.Positions.TreePassiveRoundCrossVolume

@[expose] public section

/-!
# A sufficiently wide successful table has the characteristic of its detecting action
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.LogSquared.Models GI.LogSquared.Models.PowerCode
variable {T E : Type} [Group T] [DecidableEq T] [Field E]
    {p r b : ℕ} [Fact p.Prime] [CharP E p]

omit [Fact p.Prime] [CharP E p] [DecidableEq T] in
theorem cross_count {F : Type} [Field F] [Finite F] {ℓ m a : ℕ}
    [Fact ℓ.Prime] (hf : Nat.card F = ℓ^a) (hp : (ℓ : E) ≠ 0)
    (h : PairedWitness T F m) (ha : squareAction T E r) :
    m * Nat.clog 2 (ℓ^a) ≤ 48 * Nat.clog 2 (r+2) := by
  let _ := Fintype.ofFinite F
  have : CharP F ℓ := charP_of_card_eq_prime_pow
    (show Fintype.card F = ℓ^a by rw [← Nat.card_eq_fintype_card,hf])
  rw [← hf]
  exact cross_width hp h ha

theorem forced_prime {u : List T} {hu : ∀ x, x ∈ u}
    {a : GI.LogSquared.Models.Answer u.length} (h : Ready hu a)
    (ha : squareAction T E r) (hb : 512 ≤ b)
    (hl : b * Nat.clog 2 (r+2) < a.1.val.m * Nat.clog 2 (a.1.val.p ^ a.1.val.a)) :
    a.1.val.p = p := by
  by_contra hn
  have : Fact a.1.val.p.Prime := ⟨a.1.fits.2.1⟩
  have : NeZero a.1.val.a := ⟨Nat.ne_of_gt a.1.fits.2.2.1⟩
  let _ := build a.1.val.p a.1.val.a
  have hf := PowerCode.size a.1.val.p a.1.val.a
  have hd := Certified.field_block a.1.fits hf h.1.1 h.1.2.1
  have hp : (a.1.val.p : E) ≠ 0 := by
    intro hz
    exact hn ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) a.1.fits.2.1).mp
      ((CharP.cast_eq_zero_iff E p _).mp hz)).symm
  have he := cross_count hf hp hd ha
  exact (not_lt_of_ge (he.trans (Nat.mul_le_mul_right _ (by omega : 48 ≤ b)))) hl

end Passive

end Mixed
end GI.LogSquared.Positions
end

