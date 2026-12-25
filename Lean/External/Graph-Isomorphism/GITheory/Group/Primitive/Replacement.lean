module

public import GITheory.Group.Primitive.Restriction
public import Mathlib.GroupTheory.GroupAction.Jordan

@[expose] public section

/-!
# Replacing a single letter of a fixed set

Suppose every permutation on the deleted letters, with arbitrary
target letters, extends to a group element. If an element fixes all
remaining letters and moves a deleted one, replace the moved letter
by one remaining letter. The resulting commutator is a three-cycle.
Jordan's theorem rules this out in a doubly transitive group missing
the alternating group.
-/

namespace GI.Primitive

open Equiv

variable {X : Type*} {H : Subgroup (Perm X)} {S : Set X}

def Extends (H : Subgroup (Perm X)) (S : Set X) : Prop :=
  ∀ f : Perm X, ∃ h : H, ∀ x ∉ S, h.val x = f x

theorem commutator_of_replacement (he : Extends H S) (g : H)
    (hg : ∀ x ∈ S, g.val x = x) (t : Perm X) :
    (g.val * t * g.val⁻¹) * t⁻¹ ∈ H := by
  obtain ⟨h,hh⟩ := he t
  have hd : (t⁻¹ * h.val).Disjoint g.val := by
    intro x
    by_cases hx : x ∈ S
    · exact Or.inr (hg x hx)
    · exact Or.inl (by simp [hh x hx])
  have hc := hd.commute.inv_right.mul_inv_cancel
  have hconj : h.val * g.val⁻¹ * h.val⁻¹ = t * g.val⁻¹ * t⁻¹ := by
    have h' := congrArg (fun k => t * k * t⁻¹) hc
    simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
      using h'
  rw [mul_assoc, mul_assoc, ← mul_assoc t, ← hconj]
  exact H.mul_mem g.property
    (H.mul_mem (H.mul_mem h.property (H.inv_mem g.property)) (H.inv_mem h.property))

variable [Fintype X] [DecidableEq X]

theorem fixes_all (hd : Double H) (hna : ¬ alternatingGroup X ≤ H)
    (he : Extends H S) (hs : S.Nonempty) (g : H) (hg : ∀ x ∈ S, g.val x = x) :
    g.val = 1 := by
  obtain ⟨z,hz⟩ := hs
  apply Perm.ext
  intro x
  change g.val x = x
  by_contra hx
  have hzx : z ≠ x := fun h => hx (h ▸ hg z hz)
  have hzy : z ≠ g.val x := fun h => hzx (g.val.injective ((hg z hz).trans h))
  have hm := commutator_of_replacement he g hg (swap z x)
  rw [mul_swap_eq_swap_mul, mul_inv_cancel_right, swap_inv, hg z hz] at hm
  have ht : MulAction.IsMultiplyPretransitive H X 2 :=
    MulAction.is_two_pretransitive_iff.mpr (fun h h' => hd h h')
  exact hna (Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem
    (MulAction.isPreprimitive_of_is_two_pretransitive ht)
    (Perm.isThreeCycle_swap_mul_swap_same hzy hzx hx) hm)

theorem restrict_injective (hd : Double H) (hna : ¬ alternatingGroup X ≤ H)
    (he : Extends H S) (hs : S.Nonempty) : Function.Injective (restrict H S) := by
  intro g h hgh
  have hfix (x : X) (hx : x ∈ S) : (h.val⁻¹ * g.val) x = x := by
    have heq : g.val x = h.val x :=
      congrArg Subtype.val (DFunLike.congr_fun hgh (⟨x,hx⟩ : S))
    exact h.val.symm_apply_eq.mpr heq
  have h1 := fixes_all hd hna he hs
    ⟨_, H.mul_mem (H.inv_mem h.property.1) g.property.1⟩ hfix
  exact Subtype.ext (inv_mul_eq_one.mp h1).symm

end GI.Primitive
