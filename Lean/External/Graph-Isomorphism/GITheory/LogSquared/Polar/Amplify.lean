module

public import GITheory.LogSquared.Polar.Triangle

@[expose] public section

/-!
# Full upper parameters in a subgroup of small index

One collision in the coset space gives a nonzero strictly upper
triangular parameter. Elementary congruences then give every
zero-diagonal parameter. The parameter map may have a kernel.
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
open Matrix
open scoped MatrixGroups
variable {F : Type} [Field F] {k : ℕ}
    {i j p q : Fin k}

variable {G : Type} [Group G]

structure Shears (F G : Type) [Field F] [Group G] (k : ℕ) where
  act : Square F k → G
  add : ∀ x y, act (x+y) = act x * act y

namespace Shears

variable (u : Shears F G k) (H : Subgroup G)

theorem zero : u.act 0 = 1 := by
  have h := u.add 0 0
  rw [zero_add] at h
  exact (mul_left_cancel ((mul_one _).trans h)).symm

theorem sub (x y : Square F k) : u.act (x-y) = (u.act y)⁻¹ * u.act x := by
  rw [eq_inv_mul_iff_mul_eq,← u.add,add_sub_cancel]

def permitted : AddSubgroup (Square F k) where
  carrier := {x | u.act x ∈ H}
  zero_mem' := by change u.act 0 ∈ H; rw [u.zero]; exact H.one_mem
  add_mem' := by
    intro x y hx hy
    change u.act (x+y) ∈ H
    rw [u.add]
    exact H.mul_mem hx hy
  neg_mem' := by
    intro x hx
    change u.act (-x) ∈ H
    rw [← zero_sub,u.sub,u.zero,mul_one]
    exact H.inv_mem hx

theorem seed [Finite G] [Finite F] (h : H.index < Nat.card F^(k.choose 2)) :
    ∃ X ∈ u.permitted H, ∃ i j, X i j ≠ 0 ∧ X j i = 0 := by
  let f := fun a : Triangle F k => QuotientGroup.mk (s := H) (u.act (strict a))
  have hn : ¬Function.Injective f := by
    intro hi
    have hb := Nat.card_le_card_of_injective f hi
    rw [triangle_count,← Subgroup.index_eq_card] at hb
    exact h.not_ge hb
  obtain ⟨x,y,he,hne⟩ := Function.not_injective_iff.mp hn
  have hx : strict (x-y) ∈ u.permitted H := by
    change u.act (strict (x-y)) ∈ H
    rw [map_sub,u.sub]
    exact QuotientGroup.eq.mp he.symm
  have hd : ∃ a, (x-y) a ≠ 0 := by
    by_contra! hn
    exact hne (sub_eq_zero.mp (funext hn))
  obtain ⟨⟨j,i⟩,hi⟩ := hd
  exact ⟨_,hx,⟨i.val,i.isLt.trans j.isLt⟩,j,by rwa [strict_read],strict_zero _ i.isLt.le⟩

theorem amplify [Finite G] [Finite F] {σ : F →+* F}
    (hs : Stable (u.permitted H) σ) (hk : 4 ≤ k) (h : H.index < Nat.card F^(k.choose 2))
    (x : Triangle F k) : u.act (strict x) ∈ H := by
  obtain ⟨X,hx,_,_,hn,hz⟩ := u.seed H h
  exact hs.fill hk hx hn hz _ fun _ => strict_zero _ le_rfl

end Shears
end GI.LogSquared.Polar
