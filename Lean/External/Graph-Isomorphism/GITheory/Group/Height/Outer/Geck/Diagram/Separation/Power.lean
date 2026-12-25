module

public import GITheory.Group.Height.Outer.Geck.Diagram.Separation.Minor

@[expose] public section

/-!
# Separating folded root characters

The signed cofactors annihilate the first row. On the second they
give a power whose exponent is the principal minor and hence strictly
between zero and the order of the chosen element.
-/

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} {e : ℕ} [Finite ι] [P.IsReduced]
  {G : Type*} [Group G]

theorem fold_separation_powers (h : TwistedType b e) (D : Diagram b)
    (t : G) (ht : 7 < orderOf t) (i j : ι) (hne : orb D i ≠ orb D j)
    (hs : b.IsPos i ↔ b.IsPos j) :
    (t ^ fold D i i) ^ (-fold D i j) * (t ^ fold D i j) ^ fold D i i = 1 ∧
      (t ^ fold D j i) ^ (-fold D i j) * (t ^ fold D j j) ^ fold D i i ≠ 1 := by
  have hnd : ¬ (orderOf t : ℤ) ∣ fold D i i * fold D j j - fold D i j * fold D j i := by
    intro hd
    obtain ⟨hl,hu⟩ := fold_minor_bounds h D i j hne hs
    have := Nat.le_of_dvd (by omega) (Int.natCast_dvd.mp hd)
    omega
  constructor
  · rw [← zpow_mul,← zpow_mul,← zpow_add]
    convert zpow_zero t using 2
    ring
  · rw [← zpow_mul,← zpow_mul,← zpow_add,ne_eq,← orderOf_dvd_iff_zpow_eq_one]
    convert hnd using 2
    ring

theorem fold_separation_of_order (h : TwistedType b e) (D : Diagram b)
    (t : G) (ht : 7 < orderOf t) (i j : ι) (hne : orb D i ≠ orb D j)
    (hs : b.IsPos i ↔ b.IsPos j) :
    ∃ a c : G, a ^ fold D i i * c ^ fold D i j = 1 ∧
      a ^ fold D j i * c ^ fold D j j ≠ 1 := by
  refine ⟨t ^ (-fold D i j),t ^ fold D i i,?_⟩
  have he (k : ι) :
      (t ^ (-fold D i j)) ^ fold D k i * (t ^ fold D i i) ^ fold D k j =
        (t ^ fold D k i) ^ (-fold D i j) * (t ^ fold D k j) ^ fold D i i :=
    congrArg₂ (· * ·) (zpow_comm _ _ _) (zpow_comm _ _ _)
  rw [he,he]
  exact fold_separation_powers h D t ht i j hne hs

end GI.Geck.Bruhat
