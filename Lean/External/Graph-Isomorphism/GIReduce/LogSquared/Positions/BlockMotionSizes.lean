module

public import GIReduce.LogSquared.Positions.BlockMotionEquivariant

@[expose] public section

/-!
# Block width and multiplicity are preserved even if the field identification changes
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

open Module

theorem equal_rank {k l V W : Type} [Field k] [Field l] [Finite k]
    [AddCommGroup V] [AddCommGroup W] [Module k V] [Module l W]
    [Module.Finite k V] [Module.Finite l W]
    (e : k ≃ l) (f : V ≃ W) : finrank k V = finrank l W := by
  apply Nat.pow_right_injective (show 2 ≤ Nat.card k from Finite.one_lt_card)
  have h := Nat.card_congr f
  rw [Module.natCard_eq_pow_finrank (K := k),Module.natCard_eq_pow_finrank (K := l) (V := W),
    ← Nat.card_congr e] at h
  exact h

namespace ArrayChart
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    {N : Subgroup G} [N.Normal]
    {Z : Type} [AddCommGroup Z] [Module A Z] [Module (ZMod p) Z]
    {U : Sections.Cover A (ZMod p) G Z} {P : Presentation p U.twist N}
    (R : ArrayChart U P) {i j : Fin P.n} {g : G}
    (h : P.D.W.act i (QuotientGroup.mk' N g) = j)

include h

theorem width : P.d i = P.d j := by
  have e := equal_rank (P.D.arrow i j _ h).toEquiv (P.move i j g h).toEquiv
  simp only [finrank_matrix,Fintype.card_fin,finrank_self,mul_one,← sq] at e
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) e

include R in
theorem multiplicity : R.copies i = R.copies j := by
  have e := equal_rank (P.D.arrow i j _ h).toEquiv
    (Equiv.ofBijective (R.cross i j g) ⟨R.cross_inj h,R.cross_onto h⟩)
  simp only [Block,Arrays,finrank_matrix,Fintype.card_fin,finrank_self,mul_one,width h] at e
  exact Nat.eq_of_mul_eq_mul_right (NeZero.pos _) e

end ArrayChart

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

