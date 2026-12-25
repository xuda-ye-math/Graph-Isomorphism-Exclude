module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Data

@[expose] public section

/-!
# The total number of rows below a small root

Equal fibers partition the child indices, so the total charge uses the
product of two single-exponential bounds.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Tree.SmallRoot

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Position.Batches Ideals Aggregate

variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G] [Ring W]
    [Algebra (ZMod p) W] [Finite W] {P R : Family (ZMod p) G W} {x y : W} {d : Hand}
    {A : Demand P R x y d} {s C : ℕ} (S : SmallRoot A s C)

theorem child_count : S.child.n = S.deck.size * S.k := by
  have size (i : S.deck.Index) : Nat.card {z // S.proj z = i} = S.k := by
    have e : {z | S.proj z = i} = S.level.mem i := Set.ext fun z => (S.mem i z).symm
    change Set.ncard {z | S.proj z = i} = _
    rw [e, S.card]
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv S.proj)
  rw [Nat.card_sigma, Nat.card_fin] at h
  rw [← h]
  simp only [size, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem child_bound : S.child.n ≤ 2 ^ ((2 * C + 2) * s) := by
  have hw : max 1 (s ^ 2) ≤ 2 ^ (2 * s) := by
    rw [Nat.mul_comm 2 s, pow_mul]
    exact max_le (Nat.pow_pos (Nat.pow_pos (by decide))) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2)
  rw [S.child_count]
  calc
    S.deck.size * S.k ≤ 2 ^ (C * s) * (2 ^ (2 * s) * 2 ^ (C * s)) :=
      Nat.mul_le_mul S.small.le (S.width.trans (Nat.mul_le_mul hw le_rfl))
    _ = 2 ^ ((2 * C + 2) * s) := by rw [← pow_add, ← pow_add]; congr 1; ring

end GI.Auxiliary.SingleExponential.Components.Synchronization.Tree.SmallRoot
