module

public import GITheory.LogSquared.Models.Catalogue
public import GITheory.Group.Classification.Bridge.Classical.Unitary
public import GITheory.Group.Height.Outer.PSU.Base.Field

@[expose] public section

/-!
# Recovering the field parameter from the Hermitian involution
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open GI.Hermitian

variable [Finite F]

theorem field_order (F : Type) [Field F] [Finite F] (p : ℕ) [CharP F p] :
    ∃ r : ℕ, 1 ≤ r ∧ Nat.card F = p ^ r := by
  let _ := Fintype.ofFinite F
  obtain ⟨r, _, hr⟩ := FiniteField.card F p
  exact ⟨r, r.property, (Nat.card_eq_fintype_card).trans hr⟩

variable [StarRing F]

theorem fixed_power {x : F} (h : star x = x) : x ^ Nat.card (fixed F) = x := by
  let _ := Fintype.ofFinite (fixed F)
  rw [Nat.card_eq_fintype_card]
  exact congrArg Subtype.val (FiniteField.pow_card (⟨x,h⟩ : fixed F))

omit [Finite F] in
theorem star_or_self (f : F →+* F) (hf : ∀ x, star x = x → f x = x)
    (x : F) : f x = x ∨ f x = star x := by
  have ht := hf (x+star x) (by rw [star_add, star_star, add_comm])
  have hn := hf (x*star x) (by rw [star_mul, star_star])
  rw [map_add] at ht
  rw [map_mul] at hn
  apply or_iff_not_imp_left.mpr
  intro h
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (f x - x)*(f x - star x) = 0 from by
    linear_combination f x * ht - hn)).resolve_left (sub_ne_zero.mpr h)

theorem unitary_field (p : ℕ) [CharP F p] [Fact p.Prime] {z : F} (hz : star z ≠ z) :
    ∃ r : ℕ, 1 ≤ r ∧ Nat.card F = (p^r)^2 ∧ ∀ x : F, star x = x^(p^r) := by
  obtain ⟨r,hr,hq⟩ := field_order (fixed F) p
  have hk := Height.OuterBudget.Unitary.fixed_card hz
  rw [hq] at hk
  refine ⟨r,hr,hk,?_⟩
  let f := iterateFrobenius F p r
  have hm : ∀ x : F, f x = x ∨ f x = star x :=
    star_or_self f (fun x hx => by
      change x^(p^r) = x
      rw [← hq, fixed_power hx])
  obtain ⟨y,hy⟩ := Simple.ClassicalBridge.power_moved
    (hq ▸ (Finite.one_lt_card (α := fixed F) : 1 < Nat.card (fixed F)) : 2 ≤ p^r) hk
  have hfy : f y ≠ y := hy
  have hs := (hm y).resolve_left hfy
  intro x
  change star x = f x
  rcases hm x with he|he
  · rcases hm (x+y) with hu|hu
    · rw [map_add, he] at hu
      exact (hfy (add_left_cancel hu)).elim
    · rw [map_add, star_add, ← hs] at hu
      exact (add_right_cancel hu).symm
  exact he.symm

end GI.LogSquared.Models

