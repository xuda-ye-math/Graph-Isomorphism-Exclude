module

public import Mathlib.GroupTheory.Subgroup.Simple
public import GITheory.Abelian.Letters.Lift

@[expose] public section

/-!
# From one commutator to every element of a simple subgroup

The subgroup of elements admitting a lift that fixes the image of X
is normal as soon as some lift of every conjugator commutes with X.
-/

namespace GI.Abelian.Letters

open scoped commutatorElement

namespace Lift

variable {H Q R : Type*} [Group H] [Group Q] [Ring R] (L : Lift H Q R)

def fixes (x : R) : Subgroup H where
  carrier := {h | (L.f h : R)*x = x}
  one_mem' := by change (L.f 1 : R)*x = x; rw [map_one,Units.val_one,one_mul]
  mul_mem' := by
    intro a b ha hb
    change (L.f (a*b) : R)*x = x
    rw [map_mul,Units.val_mul,mul_assoc,show (L.f b : R)*x = x from hb]
    exact ha
  inv_mem' := by
    intro a ha
    change (L.f a⁻¹ : R)*x = x
    rw [map_inv]
    exact (congrArg (fun y => (↑(L.f a)⁻¹ : R)*y)
      (show (L.f a : R)*x = x from ha)).symm.trans (Units.inv_mul_cancel_left _ _)

variable {K : Type*} [Group K] (ι : K →* Q) (x : R)

def fixedImage : Subgroup K := ((L.fixes x).map L.q).comap ι

theorem mem_fixedImage (k : K) :
    k ∈ L.fixedImage ι x ↔ ∃ h : H, (L.f h : R)*x = x ∧ L.q h = ι k := Iff.rfl

theorem fixedImage_normal (hc : ∀ k, Commute (L.unit (ι k) : R) x) :
    (L.fixedImage ι x).Normal := by
  constructor
  intro k hk g
  obtain ⟨h,hx,he⟩ := (L.mem_fixedImage _ _ _).mp hk
  let u := L.rep (ι g)
  have hu : Commute (L.f u : R) x := hc g
  refine (L.mem_fixedImage _ _ _).mpr ⟨u*h*u⁻¹,?_,?_⟩
  · rw [map_mul,map_mul,map_inv,Units.val_mul,Units.val_mul,mul_assoc,hu.units_inv_left.eq,
      ← mul_assoc,mul_assoc _ _ x,hx,hu.eq,mul_assoc,Units.mul_inv,mul_one]
  · rw [map_mul,map_mul,map_inv,he,show L.q u = ι g from L.section_eq _,map_mul,map_mul,map_inv]

theorem fixedImage_full [IsSimpleGroup K] (hc : ∀ k, Commute (L.unit (ι k) : R) x)
    {k : K} (hk : k ≠ 1) (h : k ∈ L.fixedImage ι x) : L.fixedImage ι x = ⊤ := by
  have := L.fixedImage_normal ι x hc
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (L.fixedImage ι x) with h₀ | h₁
  · exact (hk (Subgroup.mem_bot.mp (h₀ ▸ h))).elim
  · exact h₁

end Lift
end GI.Abelian.Letters
