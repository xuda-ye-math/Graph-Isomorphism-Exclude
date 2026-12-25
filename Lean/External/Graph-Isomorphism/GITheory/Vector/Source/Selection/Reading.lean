module

public import GITheory.Group.Simple.Factors
public import Mathlib.Algebra.Group.Subgroup.Finite

@[expose] public section

/-!
# Reading an inner action from commuting lifts

Only the linear images of distinct lifts need commute. The lifts themselves
need not centralize or normalize each other in the acting group. An element
of the generated subgroup acts on each image by an inner automorphism,
whose coordinate in the simple quotient is unique.
-/

namespace GI.Vector.Source.Selection

open Subgroup

variable {G L T : Type*} [Group G] [Group L] [Group T]
    {ρ : G →* L} {U : Subgroup G}

/-- A lift that realizes the observed conjugation on one factor. -/
def Matches (ρ : G →* L) {U : Subgroup G} (g : G) (u : U) : Prop :=
  ∀ x : U, MulAut.conj (ρ g) (ρ x.val) = ρ (MulAut.conj u x).val

namespace Matches

theorem own (ρ : G →* L) (u : U) : Matches ρ u.val u := by
  intro x
  simp only [MulAut.conj_apply,coe_mul,coe_inv,map_mul,map_inv]

theorem other {g : G} (h : ∀ x ∈ U, ρ g * ρ x = ρ x * ρ g) :
    Matches ρ g (1 : U) := by
  intro x
  rw [map_one,MulAut.one_apply,MulAut.conj_apply,h _ x.property,mul_inv_cancel_right]

theorem mul {g k : G} {u v : U} (h : Matches ρ g u) (e : Matches ρ k v) :
    Matches ρ (g * k) (u * v) := by
  intro x
  rw [map_mul,map_mul,map_mul,MulAut.mul_apply,MulAut.mul_apply,e,h]

theorem inv {g : G} {u : U} (h : Matches ρ g u) :
    Matches ρ g⁻¹ u⁻¹ := by
  intro x
  apply (MulAut.conj (ρ g)).injective
  rw [h,← MulAut.mul_apply,← map_mul,← map_mul,mul_inv_cancel,map_one,map_one,
    MulAut.one_apply,← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one,MulAut.one_apply]

variable [IsSimpleGroup T] [Group.IsPerfect T]
    (π : U →* T) (onto : Function.Surjective π)
    (agree : ∀ a b : U, ρ a.val = ρ b.val → π a = π b)

include onto agree in
theorem trivial {g : G} {u : U} (h : Matches ρ g u) (hg : ρ g = 1) : π u = 1 := by
  rw [← Subgroup.mem_bot,← Simple.center_bot,mem_center_iff]
  intro y
  obtain ⟨x,rfl⟩ := onto y
  have he := h x
  rw [hg,map_one,MulAut.one_apply] at he
  have hm := agree x _ he
  rw [MulAut.conj_apply,map_mul,map_mul,map_inv] at hm
  exact (eq_mul_inv_iff_mul_eq.mp hm)

include onto agree in
theorem unique {g k : G} {u v : U} (h : Matches ρ g u) (e : Matches ρ k v)
    (hg : ρ g = ρ k) : π u = π v := by
  have he := (h.inv.mul e).trivial π onto agree (by rw [map_mul,map_inv,hg,inv_mul_cancel])
  rwa [map_mul,map_inv,inv_mul_eq_one] at he

end Matches

/-- The subgroup of elements acting by conjugation from the given lift. -/
def inner (ρ : G →* L) (U : Subgroup G) : Subgroup G where
  carrier := {g | ∃ u : U, Matches ρ g u}
  one_mem' := ⟨1,Matches.own ρ (1 : U)⟩
  mul_mem' := by
    rintro g k ⟨u,h⟩ ⟨v,e⟩
    exact ⟨u*v,h.mul e⟩
  inv_mem' := by
    rintro g ⟨u,h⟩
    exact ⟨u⁻¹,h.inv⟩

variable [IsSimpleGroup T] [Group.IsPerfect T]
    (ρ : G →* L) (π : U →* T) (onto : Function.Surjective π)
    (agree : ∀ a b : U, ρ a.val = ρ b.val → π a = π b)

include onto agree in
theorem read_inner (D : Subgroup G) (hd : D ≤ inner ρ U) :
    ∃ f : D →* T, ∀ g : D, ∀ u : U, Matches ρ g.val u → f g = π u := by
  have hh (g : D) : ∃ u : U, Matches ρ g.val u := hd g.property
  choose w hw using hh
  let f : D →* T :=
    { toFun := fun g => π (w g)
      map_one' := (hw 1).trivial π onto agree (map_one ρ)
      map_mul' := fun g k => by
        rw [← map_mul]
        exact (hw (g*k)).unique π onto agree ((hw g).mul (hw k)) rfl }
  exact ⟨f,fun g u hu => (hw g).unique π onto agree hu rfl⟩

end GI.Vector.Source.Selection
