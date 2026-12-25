module

public import GITheory.LogSquared.ShortClass.Alternating
public import GITheory.FPT.Outer

@[expose] public section

/-!
# Closing a short conjugacy class under the full automorphism group

There is no need to list automorphisms to find the initial element.
The full orbit only serves to bound the orbit under a given group.
-/

set_option autoImplicit false
namespace GI.LogSquared.ShortClass
open Matrix GI.ClassicalGroup GI.Simple GI.LogSquared.Models
open scoped MatrixGroups

variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] {d : ℕ}

theorem classified (main : CFSG) (hd : EmbedsSym d T) : Has T (d ^ orderPower) := by
  rcases main.alternatives T with (ha | hc | he) | hs
  · exact alternating ha hd
  · exact classical_case hc hd
  · exact cheap (fun {_} hf => exceptional he hf) hd
  exact cheap (fun {_} hf => sporadic hs hf) hd

def orbit (x : T) := Set.range fun f : MulAut T => f x

omit [IsSimpleGroup T] [Group.IsPerfect T] in
theorem orbit_le (x : T) :
    (orbit x).ncard ≤ Nat.card (Outer T) * (conjugatesOf x).ncard := by
  let R := fun y : Outer T × (conjugatesOf x) => y.1.out y.2.val
  have hs : orbit x ⊆ Set.range R := by
    rintro _ ⟨f,rfl⟩
    let y : Outer T := QuotientGroup.mk f
    have h : y.out⁻¹ * f ∈ inner T := QuotientGroup.eq.mp (Quotient.out_eq y)
    obtain ⟨z,hz⟩ := h
    have he : y.out * MulAut.conj z = f := by rw [hz,mul_inv_cancel_left]
    refine ⟨(y,⟨MulAut.conj z x,isConj_iff.mpr ⟨z,rfl⟩⟩),?_⟩
    exact congrArg (fun a : MulAut T => a x) he
  refine (Set.ncard_le_ncard hs).trans ?_
  rw [← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans ?_
  rw [Set.ncard_univ,Nat.card_prod,Nat.card_coe_set_eq]

noncomputable def degreePower := CFSG.Scale.outerPower + orderPower

theorem small (main : CFSG) (hd : EmbedsSym d T) {x : T}
    (hx : (conjugatesOf x).ncard ≤ d ^ orderPower) : (orbit x).ncard ≤ d ^ degreePower := by
  rw [degreePower,pow_add]
  exact (orbit_le x).trans (Nat.mul_le_mul (main.outer_order T d hd) hx)

end GI.LogSquared.ShortClass
