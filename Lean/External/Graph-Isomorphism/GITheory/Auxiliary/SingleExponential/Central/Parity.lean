module

public import GITheory.Auxiliary.SingleExponential.Central.Transition
public import GITheory.Group.Simple.Alternating.Natural

@[expose] public section

/-!
# A two-element complement in the automorphisms of a large alternating group

Under the natural identification, an even relabelling is inner. An odd
one becomes the chosen transposition after right multiplication by a
specified even relabelling.
-/

namespace GI.Auxiliary.SingleExponential.Central

open Equiv

variable {X : Type*} [Fintype X] [DecidableEq X]

def flip (a b : X) : MulAut (alternatingGroup X) := MulAut.conjNormal (swap a b)

@[simp] theorem flip_square (a b : X) : flip a b * flip a b = 1 := by
  rw [flip,← map_mul,swap_mul_self,map_one]

@[simp] theorem flip_inv (a b : X) : (flip a b)⁻¹ = flip a b :=
  (eq_inv_of_mul_eq_one_left (flip_square a b)).symm

def parity (a b : X) : Subgroup (MulAut (alternatingGroup X)) where
  carrier := {u | u = 1 ∨ u = flip a b}
  one_mem' := .inl rfl
  mul_mem' := by
    rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp
  inv_mem' := by rintro _ (rfl | rfl) <;> simp

theorem mem_parity (a b : X) (u : MulAut (alternatingGroup X)) :
    u ∈ parity a b ↔ u = 1 ∨ u = flip a b := Iff.rfl

variable {a b : X} (hab : a ≠ b)

def correction (hab : a ≠ b) (σ : Perm X) : alternatingGroup X :=
  if h : Perm.sign σ = 1 then
    ⟨σ⁻¹,Perm.mem_alternatingGroup.mpr (by rw [map_inv,h,inv_one])⟩
  else
    ⟨σ⁻¹ * swap a b,Perm.mem_alternatingGroup.mpr (by
      rw [map_mul,map_inv,(Int.units_eq_one_or _).resolve_left h,Perm.sign_swap hab,inv_mul_cancel])⟩

theorem adjusted (σ : Perm X) :
    (MulAut.conjNormal σ : MulAut (alternatingGroup X)) * MulAut.conj (correction hab σ)
      ∈ parity a b := by
  rw [← MulAut.conjNormal_val,← map_mul,mem_parity,correction]
  split
  · left
    simp
  · right
    simp [flip]

variable (hx : 7 ≤ Nat.card X)

include hx hab

theorem trivial (x : alternatingGroup X) (h : MulAut.conj x ∈ parity a b) : x = 1 := by
  have hi := (Alternating.conjugation_bijective hx).1
  rw [← MulAut.conjNormal_val,mem_parity] at h
  rcases h with h | h
  · exact Subtype.ext ((map_eq_one_iff _ hi).mp h)
  have he : x.val = swap a b := hi h
  have hs := Perm.mem_alternatingGroup.mp x.property
  rw [he,Perm.sign_swap hab] at hs
  exact False.elim ((by decide : (-1 : ℤˣ) ≠ 1) hs)

theorem adjust (u : MulAut (alternatingGroup X)) :
    ∃ t, u * MulAut.conj t ∈ parity a b := by
  obtain ⟨σ,rfl⟩ := (Alternating.conjugation_bijective hx).2 u
  exact ⟨_,adjusted hab σ⟩

end GI.Auxiliary.SingleExponential.Central
