module

public import GIReduce.LogSquared.Positions.TreePassiveRoundModelSplit

@[expose] public section

/-!
# Central splitting for the three nonorthogonal tags of the actual recognition scan
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.LogSquared.Models GI.LogSquared.Classical.Twist.Data
open GI.ClassicalGroup GI.Simple.ClassicalBridge Matrix
open scoped MatrixGroups
variable {T F : Type} [Group T] [Field F] [DecidableEq T] [DecidableEq F]
    {u : List T} {hu : ∀ x, x ∈ u} {n : ℕ}

variable [Fintype F] {b : Parameter} {s : CoverTable F} {a : Tag F b.m}

theorem recognized_split (c : CoverFacts) (hb : Fits u.length b)
    (hf : Nat.card F = b.p^b.a) (ht : Eligible b a) (h : ScalarModel hu s b a)
    (hn : ∀ A, a ≠ .quad A) : SplitModel T F b.m := by
  have : Fact b.p.Prime := ⟨hb.2.1⟩
  have : CharP F b.p := charP_of_card_eq_prime_pow
    (show Fintype.card F = b.p^b.a by rwa [← Nat.card_eq_fintype_card])
  have hm := hb.1
  have ha := hb.2.2.1
  cases a with
  | sl =>
    apply split_linear _ h.1
    obtain ⟨m,he⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ b.m by omega)
    rw [he]
    exact c.sl (by omega)
  | sp =>
    change b.m = 2*(b.m/2) at ht
    exact split_catalogue _ h.1 h.2 (c.sp hf ha (by omega)) (by
      rw [Nat.card_sum,Nat.card_fin]; omega)
  | su =>
    change b.a = (b.a/2)*2 at ht
    have hq : Nat.card F = (b.p^(b.a/2))^2 := by rw [← pow_mul,← ht,hf]
    exact split_catalogue _ h.1 h.2 (c.su hq (by omega) (by omega)) (Nat.card_fin _)
  | quad A => exact (hn _ rfl).elim

end Passive

end Mixed
end GI.LogSquared.Positions
end

