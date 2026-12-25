module

public import GITheory.Auxiliary.SingleExponential.Central.Cycles

@[expose] public section

/-!
# Inverting and transporting the standard three-cycles

An additional transposition makes a swap of the two common letters even.
For two such choices there is a third avoiding both pairs and the moving
letter. This gives a comparison using only commuting permutations.
-/

namespace GI.Auxiliary.SingleExponential.Central

open Equiv Equiv.Perm

variable {X : Type*} {a b : X}

structure Spare (a b : X) where
  left : Point a b
  right : Point a b
  ne : left ≠ right

namespace Spare

variable (d : Spare a b)

def Avoids (i : Point a b) := i ≠ d.left ∧ i ≠ d.right

theorem distinct : d.left.val ≠ d.right.val := fun e => d.ne (Subtype.ext e)

variable [Fintype X] [DecidableEq X] (hab : a ≠ b)

include hab in
theorem fresh (hx : 9 ≤ Nat.card X) (l : List (Point a b)) (hl : l.length ≤ 5) :
    ∃ d : Spare a b, ∀ i ∈ l, d.Avoids i := by
  have hn : 1 < (l.toFinsetᶜ).card := by
    rw [Finset.card_compl]
    have := count_points hab
    have := l.toFinset_card_le
    omega
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hn
  simp only [Finset.mem_compl,List.mem_toFinset] at hi hj
  exact ⟨⟨i,j,hij⟩,fun k hk => ⟨fun e : k = i => hi (e ▸ hk),fun e : k = j => hj (e ▸ hk)⟩⟩

def double {c e : X} (h : c ≠ e) : alternatingGroup X :=
  ⟨swap c e * swap d.left.val d.right.val,mem_alternatingGroup.mpr
    (by rw [sign_mul,sign_swap h,sign_swap d.distinct]; simp)⟩

section

omit [Fintype X]

theorem outside {i : Point a b} (hi : d.Avoids i) :
    swap d.left.val d.right.val i.val = i.val :=
  swap_apply_of_ne_of_ne (fun e => hi.1 (Subtype.ext e)) (fun e => hi.2 (Subtype.ext e))

theorem first : swap d.left.val d.right.val a = a :=
  swap_apply_of_ne_of_ne d.left.property.1.symm d.right.property.1.symm

theorem second : swap d.left.val d.right.val b = b :=
  swap_apply_of_ne_of_ne d.left.property.2.symm d.right.property.2.symm

end

theorem swaps_left : (d.double hab).val a = b := by
  simp only [double,mul_apply,d.first,swap_apply_left]

theorem swaps_right : (d.double hab).val b = a := by
  simp only [double,mul_apply,d.second,swap_apply_right]

theorem fixes {i : Point a b} (hi : d.Avoids i) : (d.double hab).val i.val = i.val := by
  simp only [double,mul_apply,d.outside hi,swap_apply_of_ne_of_ne i.property.1 i.property.2]

theorem inverts {i : Point a b} (hi : d.Avoids i) :
    MulAut.conj (d.double hab) (cycle hab i) = (cycle hab i)⁻¹ := by
  apply Subtype.ext
  let σ := (d.double hab).val
  change σ * (swap a b * swap b i.val) * σ⁻¹ = (swap a b * swap b i.val)⁻¹
  rw [← mul_assoc,mul_swap_eq_swap_mul σ,mul_assoc _ σ,mul_swap_eq_swap_mul σ,
    ← mul_assoc,mul_inv_cancel_right,d.swaps_left hab,d.swaps_right hab,d.fixes hab hi,
    mul_inv_rev,swap_inv,swap_inv,swap_comm b a,mul_swap_eq_swap_mul (swap a b),
    swap_apply_left,swap_apply_of_ne_of_ne i.property.1 i.property.2]

theorem commute (e : Spare a b) (hl : d.Avoids e.left) (hr : d.Avoids e.right) :
    Commute (d.double hab) (e.double hab) := by
  apply Subtype.ext
  let σ := (d.double hab).val
  change σ * (swap a b * swap e.left.val e.right.val) = swap a b * swap e.left.val e.right.val * σ
  rw [← mul_assoc,mul_swap_eq_swap_mul σ,mul_assoc _ σ,mul_swap_eq_swap_mul σ,
    d.swaps_left hab,d.swaps_right hab,d.fixes hab hl,d.fixes hab hr,swap_comm b a,mul_assoc]

end Spare

theorem carry [Fintype X] [DecidableEq X] (hab : a ≠ b) (σ : alternatingGroup X)
    (ha : σ.val a = a) (hb : σ.val b = b) {i j : Point a b} (hi : σ.val i.val = j.val) :
    MulAut.conj σ (cycle hab i) = cycle hab j := by
  apply Subtype.ext
  change σ.val * (swap a b * swap b i.val) * σ.val⁻¹ = swap a b * swap b j.val
  rw [← mul_assoc,mul_swap_eq_swap_mul σ.val,mul_assoc _ σ.val,mul_swap_eq_swap_mul σ.val,
    ← mul_assoc,mul_inv_cancel_right,ha,hb,hi]

end GI.Auxiliary.SingleExponential.Central
