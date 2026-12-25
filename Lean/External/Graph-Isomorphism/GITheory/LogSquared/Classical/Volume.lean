module

public import GITheory.LogSquared.Classical.Orbit
public import GITheory.Group.LinearRoot.Count

@[expose] public section

/-!
# Paying for automorphisms of the simple quotient

The first dimension drop already absorbs q^s into a cubic in h.
This permits the elementary outer count in place of a sharp
description of the automorphism group.
-/

namespace GI.LogSquared.Classical.Natural
open Matrix Module
open scoped MatrixGroups

universe v
variable {p : ℕ} [Fact p.Prime] {F K : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
    [Field K] {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem block_volume {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hi : 2 ≤ Fintype.card ι) (hp : (p : K) ≠ 0)
    (ρ : SpecialLinearGroup (Unit ⊕ ι) F →* (V ≃ₗ[K] V)) (hn : ρ ≠ 1) :
    Nat.card F^(Fintype.card ι+1) ≤ (finrank K V)^3 := by
  let _ : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hi
  have ha : (Pair.ofFull ρ).Active := by
    by_contra h
    exact hn (MonoidHom.ext (inactive ρ h))
  obtain ⟨hpq,hd⟩ := active_estimate hp (Pair.ofFull ρ) ha
  have hm := hd.trans (Nat.mul_le_mul_right _ hpq)
  have hq : 0 < Nat.card F := Nat.card_pos
  have hs : Nat.card F ≤ finrank K V := by
    have he := (Nat.pow_le_pow_right hq hi).trans hm
    rw [sq] at he
    exact le_of_mul_le_mul_left he hq
  rw [pow_succ,show 3 = 2+1 by rfl,pow_succ (finrank K V),sq]
  exact Nat.mul_le_mul (hm.trans (Nat.mul_le_mul_right _ hs)) hs

theorem outer_price {n : ℕ} (hi : 1 ≤ n) (hp : (p : K) ≠ 0)
    (ρ : SL(n+2,F) →* (V ≃ₗ[K] V)) (hn : ρ ≠ 1) :
    Nat.card (Simple.Outer PSL(n+2,F)) ≤ (finrank K V)^24 := by
  have hc : Fintype.card (Unit ⊕ Fin (n+1)) = Fintype.card (Fin (n+2)) := by
    simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
    omega
  let e := SpecialLinearGroup.reindex F (Fintype.equivOfCardEq hc)
  have he : ρ.comp e.toMonoidHom ≠ 1 := by
    intro h
    apply hn
    ext1 a
    obtain ⟨b,rfl⟩ := e.surjective a
    exact DFunLike.congr_fun h b
  have hb := block_volume (by rw [Fintype.card_fin]; omega) hp _ he
  rw [Fintype.card_fin] at hb
  apply (LinearRoot.outer_count hi).trans
  rw [mul_assoc,pow_mul,show 24 = 3*(2*4) by rfl,pow_mul (finrank K V)]
  exact Nat.pow_le_pow_left hb _

end GI.LogSquared.Classical.Natural
