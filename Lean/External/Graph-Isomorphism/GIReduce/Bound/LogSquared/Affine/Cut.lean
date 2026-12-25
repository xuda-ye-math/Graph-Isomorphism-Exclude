module

public import GIReduce.Vector.Affine.Cuts.Charge
public import GIReduce.Bound.LogSquared.Affine.Origin

@[expose] public section

/-!
# Selector counts with no exponential scale

Bound each structural cost directly at the larger of the characteristic
and the input size. The dimension and the list lengths come from the
unchanged envelope, even after many subgroup restrictions.
-/

set_option autoImplicit false
namespace GI.LogSquared.Affine
open GI.Tables GI.FiniteAlgebra GI.Vector.Affine
open GI.LogSquaredBudget (domain domain_le power)

variable {p d k s : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d)

theorem cut_bound (h : N.Envelope k s) : N.cutCharge ≤ (max s d)^40 := by
  have hx := le_max_left s d
  have hs := h.large
  have h₂ : 2 ≤ max s d := by omega
  have hp := h.characteristic.trans (le_max_right s d)
  have hw := h.width.trans (Nat.pow_le_pow_left hx 6)
  have hsq := Nat.pow_le_pow_left hw 2
  rw [← pow_mul] at hsq
  have hm := N.algebraSize.trans hsq
  have hn := N.commutantSize.trans hsq
  have hg := h.gens.trans (Nat.pow_le_pow_left hx 12)
  have ht : (N.action.opTests N.coords).length ≤ max s d ^ 12 := by
    rw [N.action.opTests_length]
    exact (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)).trans
      ((sq N.width).symm.le.trans hsq)
  have hr := Size.mul (Size.mul hn hn) hn
  rw [Frame.cutCharge,N.action.opMoves_length]
  exact Size.plus h₂ (Size.plus h₂ (Size.plus h₂ (Size.plus h₂ (Size.plus h₂
    (Size.mul (Size.add h₂ hg hg) ht) (Size.mul hm hm)) (Size.mul hm hn))
    (Size.add h₂ hr hr)) (Size.mul (Size.one hp) (Size.mul hn hn)))
    (Size.one (by omega : 8 ≤ max s d))

theorem cut_cost (h : N.Envelope k s) : N.cutCharge ≤ LogSquaredBudget 40 80 s d := by
  have hd : d ≤ domain d s := (Nat.le_add_right d 2).trans
    (Nat.le_mul_of_pos_right _ (by omega))
  have hs : s ≤ LogSquaredBudget 1 2 s d := by
    unfold LogSquaredBudget
    exact ((Nat.le_add_right s 2).trans (Nat.le_self_pow (by decide) _)).trans
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  exact (cut_bound N h).trans (power (max_le hs (hd.trans (domain_le d s))) 40)

end GI.LogSquared.Affine
