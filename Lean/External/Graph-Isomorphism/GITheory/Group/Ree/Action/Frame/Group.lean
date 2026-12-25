module

public import GITheory.Group.Ree.Action.Frame.Alpha
public import GITheory.Group.Ree.Action.Frame.Beta
public import GITheory.Group.Ree.Action.Frame.Gamma
public import GITheory.Group.Ree.Action.Weights.Frame

@[expose] public section

/-!
# The first two rows of a small Ree element

The generators preserve the twisted exterior-square equations on every
pair of rows satisfying them. Over a finite field their inverses do as
well, so the identity frame yields equations throughout the group.
-/

namespace GI.Ree

open Matrix

variable {F : Type*} [Field F] [Finite F] {π : F ≃+* F}

private def frameMonoid (π : F ≃+* F) : Submonoid (Mat F)ˣ where
  carrier := {g | ∀ x y : Row F, Frame π x y → Frame π (x ᵥ* g.val) (y ᵥ* g.val)}
  one_mem' := by
    intro x y h
    simpa using h
  mul_mem' := by
    intro a b ha hb x y h
    rw [Units.val_mul,← vecMul_vecMul,← vecMul_vecMul]
    exact hb _ _ (ha _ _ h)

private def frameGroup (π : F ≃+* F) : Subgroup (Mat F)ˣ where
  __ := frameMonoid π
  inv_mem' := by
    intro a ha
    have h : a ^ (Nat.card (Mat F)ˣ - 1) = a⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ,Nat.sub_one_add_one_eq_of_pos Nat.card_pos,pow_card_eq_one']
    rw [← h]
    exact (frameMonoid π).pow_mem ha _

variable [CharP F 3]

theorem Frame.mul_group (hπ : Twist π) (g : group π) (x y : Row F) (h : Frame π x y) :
    Frame π (x ᵥ* g.val.val) (y ᵥ* g.val.val) := by
  have hl : group π ≤ frameGroup π := by
    apply (Subgroup.closure_le _).mpr
    intro a ha v w hv
    rcases ha with ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | ⟨t,rfl⟩ | rfl
    · exact hv.mul_alpha hπ t
    · exact hv.mul_beta hπ t
    · exact hv.mul_gamma hπ t
    · exact hv.mul_D hπ t
    exact hv.mul_reversal
  exact hl g.property x y h

theorem frame (hπ : Twist π) (g : group π) :
    Frame π (g.val.val 0) (g.val.val 1) := by
  have h := Frame.mul_group hπ g _ _ (Frame.identity π)
  change Frame π ((1 * g.val.val) 0) ((1 * g.val.val) 1) at h
  rwa [one_mul] at h

end GI.Ree
