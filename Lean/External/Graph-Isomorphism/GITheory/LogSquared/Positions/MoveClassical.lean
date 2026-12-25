module

public import GITheory.LogSquared.Positions.MoveWindow
public import GITheory.LogSquared.Models.Direct

@[expose] public section

/-!
# Linear and symplectic families at every rank
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
namespace Pack
open Matrix Equiv GI.ClassicalGroup
open scoped MatrixGroups
variable {F E T : Type} [Field F] [Field E] [Group T] {r n : ℕ}


open GI.Simple Family Module
variable [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]

theorem linear (h : ProjectiveLinear.{0,0} T) : Nonempty (Family T cap cap) := by
  obtain ⟨m,K,_,_,⟨e⟩⟩ := h
  obtain ⟨p,hp,hk⟩ := Models.quotient e
  apply window (by omega : 2 ≤ m+2) p hk.le
  have ho := LinearRoot.order_upper p hp
  rw [Nat.card_fin,← pow_two] at ho
  exact ho.trans (Nat.pow_le_pow_right Nat.card_pos
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 64)))

theorem symplectic (h : ProjectiveSymplectic.{0,0} T) : Nonempty (Family T cap cap) := by
  obtain ⟨s,hs,hl⟩ := h.four
  obtain ⟨m,K,_,_,⟨e⟩⟩ := h
  obtain ⟨p,hp,hk⟩ := Models.quotient e
  have ho := (Nat.card_le_card_of_surjective _ hp).trans
    (Nat.card_le_card_of_injective (fun g : symplecticGroup (Fin (m+1)) K => g.val)
      Subtype.val_injective)
  rw [Matrix.card_matrix,Nat.card_sum,Nat.card_fin,← two_mul,← pow_two,mul_pow] at ho
  by_cases h₂ : 2 ≤ m+1
  · apply window h₂ (p.comp Models.diagonalSp) (Models.pull_center p hk.le _ Models.diagonal_injective)
    exact ho.trans (Nat.pow_le_pow_right Nat.card_pos (Nat.mul_le_mul_right _ (by decide)))
  apply singleton _ ⟨s,hs,hl.le.trans ((by decide : 4 ≤ 20282).trans large_cap)⟩
  have h₁ : m = 0 := by omega
  subst m
  apply Models.bounded (q := Nat.card K) (by decide : 2 < 20) ho
  intro d hd
  obtain ⟨L,_,_,_,ℓ,_,⟨w⟩⟩ := Symplectic.plane K 1
  have ha := LinearRoot.central _ (Symplectic.injective ℓ) (p.comp w.toMonoidHom)
    (Models.pull_center p hk.le _ w.injective)
  exact Models.square_field hd ((Nat.card_le_card_of_injective _ (algebraMap K L).injective).trans
    (hd.field_size ha (by decide)))

end Pack
end Movement

end GI.LogSquared.Positions
end

