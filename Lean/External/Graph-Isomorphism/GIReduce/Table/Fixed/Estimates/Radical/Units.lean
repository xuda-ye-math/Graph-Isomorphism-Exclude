module

public import GIReduce.Table.Fixed.Estimates.Radical.Structure

@[expose] public section

/-!
# Sizes of lists and auxiliary actions in the radical search

The degree of one conjugation action is at most b² times the
numbering threshold. It is independent of any estimate on the
order of the automorphism group. Sifting on the disjoint union
returns a polynomial list before its final compression.
-/

namespace GI.Tables.Fixed.Radical

open GI.Simple GI.Bound GI.ChiefStep

variable {d k a : ℕ} {x : ImageTask d k} {B : Node x}

namespace Column

variable (c : Column B a)

theorem count_le : c.count ≤ x.b ^ 2 := by
  obtain ⟨T,_,_,_,_,⟨e⟩⟩ := c.power
  have h := card_le_degree_pow (RightAction.ofPerm x.P.subtype) (State.faithful x)
  rw [Nat.card_fin,← pow_two] at h
  have ht := ((c.upper.group.card_map_dvd (QuotientGroup.mk' B.group)).trans
    c.upper.group.card_subgroup_dvd_card)
  have hu := (Nat.le_of_dvd Nat.card_pos ht).trans h
  rw [Nat.card_congr e.toEquiv,Nat.card_fun,Nat.card_fin] at hu
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left (Finite.one_lt_card (α := T)) _).trans hu)

def raw (K : Node x) :=
  (RightAction.ofPerm x.P.subtype).kernelList c.space.action (List.finRange x.b)
    (List.finRange c.degree) K.gens

theorem raw_length (K : Node x) :
    (c.raw K).length ≤ x.b ^ 2 + (c.degree + x.b) * (x.b + c.degree) := by
  unfold raw
  apply le_trans (RightAction.kernelList_length _ _ _ _ _
    (RightAction.sum_base_of_faithful _ _ _ _ List.mem_finRange (State.faithful x) _))
  simp only [List.length_finRange,Fintype.card_fin]
  exact Nat.add_le_add K.length le_rfl

end Column

namespace Cost

def domain (a : ℕ) : Monomial := ⟨sparseExponent a 0,2⟩

variable (hd : 5 ≤ d)

theorem inside (x : ImageTask d k) :
    x.N ≤ (domain a).eval (Scales.mk d).P x.N :=
  (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Scales.mk d).P_pos))

include hd in
theorem auxiliary (c : Column B a) :
    c.degree ≤ (domain a).eval (Scales.mk d).P x.N := by
  apply le_trans (c.size hd)
  rw [domain,Monomial.eval,mul_comm]
  exact Nat.mul_le_mul_left _ (c.count_le.trans (Nat.pow_le_pow_left x.rows _))

include hd in
theorem raw (c : Column B a) (K : Node x) :
    (c.raw K).length ≤ ((domain a).eval (Scales.mk d).P x.N) ^ 5 := by
  have h := inside (a := a) x
  have h₂ := le_trans (by decide : 2 ≤ 16) (x.min_size.trans h)
  have hb := x.rows.trans h
  have hw := auxiliary hd c
  apply le_trans (c.raw_length K)
  exact Size.plus h₂ (Nat.pow_le_pow_left hb 2) (Size.mul
    (Size.add h₂ (Size.one hw) (Size.one hb)) (Size.add h₂ (Size.one hb) (Size.one hw)))

theorem rounds (x : ImageTask d k) : (x.b ^ 2 + 1) ^ 2 ≤ x.N ^ 6 := by
  have h₂ := le_trans (by decide : 2 ≤ 16) x.min_size
  have h := Size.plus h₂ (Nat.pow_le_pow_left x.rows 2) (Size.one (show 1 ≤ x.N by omega))
  exact (Nat.pow_le_pow_left h 2).trans (by rw [← Nat.pow_mul]; exact le_rfl)

end Cost

end GI.Tables.Fixed.Radical
