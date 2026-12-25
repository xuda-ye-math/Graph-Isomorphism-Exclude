module

public import GITheory.Group.LinearRoot.Index
public import GITheory.Group.Symplectic.Remaining

@[expose] public section

/-!
# A numerical alternative for simple groups of bounded rank

The group need only have order polynomial in a root field and
contain a suitable additive subgroup. The root can be supplied by
any nontrivial homomorphism out of SL₂. Small groups may instead
be bounded by an absolute constant.
-/

namespace GI.Simple

open scoped MatrixGroups
universe u v

/-- The additive-root option has a fixed exponent. The order formula
for the target, a matrix cover, or any other upper estimate may be
used to establish the size requirement. -/
def BoundedRoot (T : Type u) [Group T] (b : ℕ) : Prop :=
  Nat.card T ≤ 2 ^ b ∨
    ∃ (F : Type v) (_ : Field F) (_ : Finite F),
      Nat.card T ≤ Nat.card F ^ b ∧ PowerScalars T F 2

variable {T : Type u} [Group T] {F : Type v} [Field F] [Finite F] {a b d : ℕ}

theorem BoundedRoot.of_small (h : Nat.card T ≤ 2^b) : BoundedRoot.{u,v} T b :=
  Or.inl h

theorem BoundedRoot.of_field (h : PowerScalars T F 2) (ht : Nat.card T ≤ Nat.card F ^ b) :
    BoundedRoot.{u,v} T b :=
  Or.inr ⟨F,inferInstance,inferInstance,ht,h⟩

theorem BoundedRoot.of_linear (f : SL(2,F) →* T) (hf : f ≠ 1)
    (ht : Nat.card T ≤ Nat.card F ^ b) : BoundedRoot.{u,v} T b :=
  .of_field (LinearRoot.power_of_ne f hf) ht

theorem BoundedRoot.of_all (h : PowerScalars T F 1) (ht : Nat.card T ≤ Nat.card F ^ b) :
    BoundedRoot.{u,v} T b := by
  apply of_field (F := F) _ ht
  obtain ⟨u,hi,ha,hc⟩ := h
  refine ⟨u,hi,ha,fun c => ?_⟩
  obtain ⟨g,hg⟩ := hc (c^2)
  refine ⟨g,fun x => ?_⟩
  rw [← Units.val_pow_eq_pow_val c]
  simpa only [pow_one] using hg x

theorem BoundedRoot.mono (h : BoundedRoot.{u,v} T a) (hab : a ≤ b) :
    BoundedRoot.{u,v} T b := by
  rcases h with h|⟨F,_,_,ht,hs⟩
  · exact .of_small (h.trans (Nat.pow_le_pow_right (by decide) hab))
  · exact .of_field hs (ht.trans (Nat.pow_le_pow_right Nat.card_pos hab))

theorem BoundedRoot.order [Finite T] [Nontrivial T]
    (h : BoundedRoot.{u,v} T b) (hd : EmbedsSym d T) : Nat.card T ≤ d ^ (2*b) := by
  rw [pow_mul]
  have h₂ : 2 * d ≤ d^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hd.two_le
  rcases h with h|⟨F,_,_,ht,hs⟩
  · have hh : 2 ≤ d^2 := le_trans (by have := hd.two_le; omega) h₂
    exact h.trans (Nat.pow_le_pow_left hh _)
  · exact ht.trans (Nat.pow_le_pow_left ((hd.field_size hs (by decide)).trans h₂) _)

theorem BoundedRoot.small_aut [Finite T] [Nontrivial T]
    (h : BoundedRoot.{u,v} T b) (hd : EmbedsSym d T) :
    Nat.card (MulAut T) ≤ (Scales.mk d).P ^ ((2*b)^2) :=
  aut_polynomial (h.order hd)

end GI.Simple
