module

public import GIReduce.LogSquared.Positions.TreePassiveCharge

@[expose] public section

/-!
# Integer charges for new matrix representations from the model size certificates
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive

theorem log_budget {q m n k : ℕ} (hq : 1 < q) (h : q^m ≤ n^k) :
    m * Nat.clog 2 q ≤ (2*k) * Nat.clog 2 n := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = (2^Nat.clog 2 q)^m := by rw [← pow_mul,mul_comm m]
    _ ≤ (q^2)^m := Nat.pow_le_pow_left ((Binary.pow_clog_le hq).trans
      (by rw [pow_two]; exact Nat.mul_le_mul_right q hq)) _
    _ = (q^m)^2 := by rw [← pow_mul,← pow_mul,mul_comm 2]
    _ ≤ ((2^Nat.clog 2 n)^k)^2 :=
      Nat.pow_le_pow_left (h.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)) _
    _ = _ := by rw [← pow_mul,← pow_mul]; congr 1; ring

variable {G J : Type} [Group G] (B : Named G J)
    [∀ j, Finite (B.E j)] {T : J → Type} [∀ j, Group (T j)]
    (sz : ∀ j, GI.LogSquared.Models.Sizes (T j) (B.E j) (Module.finrank (B.E j) (B.V j)))
include sz

theorem square_budget (j : J) :
    Module.finrank (B.E j) (B.V j) * B.width j ≤ 128 * Nat.clog 2 (Nat.card (T j)) := by
  rw [Named.width,← mul_assoc]
  exact log_budget Finite.one_lt_card (sz j).matrices

theorem vector_budget [∀ j, Finite (T j)] [∀ j, IsSimpleGroup (T j)] (j : J) :
    B.width j ≤ 32 * Movement.axisBits T j :=
  log_budget Finite.one_lt_card ((sz j).vectors (Simple.embeds_minIndex _))

end Passive

end Mixed
end GI.LogSquared.Positions
end

