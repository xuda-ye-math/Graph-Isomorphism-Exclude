module

public import GITheory.Group.Classification.Explicit
public import GITheory.Table.Fixed.SmallSimple

@[expose] public section

/-!
# Restricting the natural degree in the automorphism dichotomy
-/

namespace GI.Simple

universe u

variable {d a : ℕ} {T : Type u} [Group T]

theorem alt_degree_le {n : ℕ} (hn : 3 ≤ n) (e : T ≃* alternatingGroup (Fin n))
    (hd : EmbedsSym d T) : n ≤ d := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have ht := hd.card
  rw [Nat.card_congr e.toEquiv] at ht
  have he := two_mul_nat_card_alternatingGroup (α := Fin n)
  rw [Nat.card_perm,Nat.card_fin] at he
  by_contra! h
  have hf := Nat.factorial_le (show d ≤ n-1 by omega)
  have hm := Nat.mul_lt_mul_of_pos_right (show 2 < n from hn) (Nat.factorial_pos (n-1))
  have hs := Nat.factorial_succ (n-1)
  rw [Nat.sub_add_cancel (by omega)] at hs
  omega

variable [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]

theorem ExceptionalAut.dichotomy (h : ExceptionalAut.{u} d a) (hd : EmbedsSym d T) :
    Nat.card (MulAut T) ≤ (Scales.mk d).P ^ max 33 a ∨
      ∃ n : ℕ, 7 ≤ n ∧ n ≤ d ∧ Nonempty (T ≃* alternatingGroup (Fin n)) := by
  by_cases ht : NaturalAlternating T
  · obtain ⟨n,hn,⟨e⟩⟩ := ht
    exact .inr ⟨n,hn,alt_degree_le (by omega) e hd,⟨e⟩⟩
  left
  by_cases hp : ProjectiveLinear.{u,0} T
  · exact (hp.small_aut hd).trans (Nat.pow_le_pow_right (Scales.mk d).P_pos (le_max_left _ _))
  exact (h T hd ht hp).trans (Nat.pow_le_pow_right (Scales.mk d).P_pos (le_max_right _ _))

theorem ExplicitClassification.dichotomy (h : ExplicitClassification.{u}) (hd : EmbedsSym d T) :
    Nat.card (MulAut T) ≤ (Scales.mk d).P ^ ((2*248^2)^2) ∨
      ∃ n : ℕ, 7 ≤ n ∧ n ≤ d ∧ Nonempty (T ≃* alternatingGroup (Fin n)) :=
  h.aut.dichotomy hd

end GI.Simple
