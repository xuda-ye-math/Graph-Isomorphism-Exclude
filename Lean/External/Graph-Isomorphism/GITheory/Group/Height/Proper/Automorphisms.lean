module

public import GITheory.Group.Height.Proper.Count
public import GITheory.Group.Simple.Partners
public import GITheory.Group.Simple.Alternating.Outer

@[expose] public section

/-!
# The mass of an automorphism group

For a simple group whose mass is the integral logarithm of its order,
the square order bound pays the outer mass directly. For a capped
alternating factor the outer mass is exactly one. We state the order
hypothesis locally and dispense with it in the natural alternating case.
-/

namespace GI.Height.Proper

open Simple

variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]

theorem two_le_mass (T : Type) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] :
    2 ≤ mass T := by
  rw [mass.simple]
  rcases basic_cases T with he|⟨n,hn,_,he⟩
  · rw [he]
    exact Nat.le_log_of_pow_le (by decide) (four_le_card (T := T))
  rw [he]
  unfold altCost
  omega

theorem aut_mass (T : Type) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] :
    mass (MulAut T) = mass T + mass (Outer T) := by
  rw [mass.quotient (Simple.inner T),
    ← mass.congr (show T ≃* Simple.inner T from MonoidHom.ofInjective conj_injective)]

omit [IsSimpleGroup T] [Group.IsPerfect T] in
theorem alt_outer (h : NaturalAlternating T) : mass (Outer T) = 1 := by
  obtain ⟨n,hn,⟨e⟩⟩ := h
  have he : Nat.card (Outer T) = 2 :=
    (Nat.card_congr (outerCongr e).toEquiv).trans
      (alternating_outer_card (show 7 ≤ Nat.card (Fin n) by simpa using hn))
  exact mass.prime Nat.prime_two he

omit [Group.IsPerfect T] in
theorem uncapped (h : ¬ NaturalAlternating T) : mass T = Nat.log 2 (Nat.card T) := by
  rcases basic_cases T with he|⟨n,hn,⟨e⟩,he⟩
  · exact (mass.simple T).trans he
  have hs : n ≤ 6 := by
    by_contra! hh
    exact h ⟨n,hh,⟨e⟩⟩
  have hu := basic_log T
  rw [he,Nat.card_congr e.toEquiv] at hu
  have hb := (alternatingGroup (Fin n)).card_le_card_group
  rw [Nat.card_perm,Nat.card_fin] at hb
  have hx := hu.trans (Nat.log_mono_right (hb.trans (Nat.factorial_le hs)))
  have : Nat.log 2 (Nat.factorial 6) = 9 := by decide
  unfold altCost at hx
  omega

theorem outer_square (h : Nat.card (MulAut T) ≤ Nat.card T ^ 2) :
    Nat.card (Outer T) ≤ Nat.card T := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := T))
  have he := Subgroup.card_eq_card_quotient_mul_card_subgroup (Simple.inner T)
  rw [← Nat.card_congr
    (show T ≃* Simple.inner T from MonoidHom.ofInjective conj_injective).toEquiv] at he
  rw [pow_two,he] at h
  exact h

theorem outer_mass (h : ¬ NaturalAlternating T → Nat.card (MulAut T) ≤ Nat.card T ^ 2) :
    mass (Outer T) ≤ mass T := by
  by_cases ha : NaturalAlternating T
  · rw [alt_outer ha]
    exact le_trans (by decide : 1 ≤ 2) (two_le_mass T)
  rw [uncapped ha]
  exact (mass.le_log _).trans (Nat.log_mono_right (outer_square (h ha)))

theorem aut_twice (h : ¬ NaturalAlternating T → Nat.card (MulAut T) ≤ Nat.card T ^ 2) :
    mass (MulAut T) ≤ 2 * mass T := by
  rw [aut_mass,two_mul]
  exact Nat.add_le_add_left (outer_mass h) _

end GI.Height.Proper
