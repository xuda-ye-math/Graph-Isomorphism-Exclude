module

public import GITheory.Group.Height.Outer.Geck.Diagram.Separation.Cycle

@[expose] public section

/-!
# A small nonzero principal minor of the folded pairing

For two full orbits, reflect the first root through any mate of the
second. Positivity of the new diagonal bounds their folded entry by
one in absolute value. If an orbit is a singleton, its column already
satisfies that bound. The other column has at most three summands.
-/

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} {e : ℕ} [Finite ι] [P.IsReduced]

theorem fold_full_bounds (h : TwistedType b e) (D : Diagram b) {n : ℕ}
    (hn : n = 2 ∨ n = 3) (hp : D.root ^ n = 1) {i j : ι}
    (hi : (orbit D i).card = n) (hj : (orbit D j).card = n)
    (hne : orb D i ≠ orb D j) (hs : b.IsPos i ↔ b.IsPos j) :
    -1 ≤ fold D i j ∧ fold D i j ≤ 1 := by
  have ht (k : ι) (hk : k ∈ orbit D j) :
      2 ≤ 2 - P.pairing i k * fold D i j -
        P.pairing i k * (fold D i j - P.pairing i k * 2) := by
    have hkc := (congrArg Finset.card ((orbit_eq_iff D j k).mpr hk)).trans hj
    have hl := pairingSum_lower h D (n := n) (by omega) (P.reflectionPerm k i)
    rw [pairingSum_reflect h,pairingSum_symmetric h D hn hp k i,
      pairingSum_eq_fold D i i hi,pairingSum_eq_fold D i k hkc,
      pairingSum_eq_fold D k k hkc,fold_self h,fold_self h,fold_orbit D i hk] at hl
    exact hl
  constructor
  · by_cases hneg : ∃ k ∈ orbit D j, P.pairing i k < 0
    · obtain ⟨k,hk,hneg⟩ := hneg
      have he := fold_entry_bounds h D hne hs hk
      have he' : P.pairing i k = -1 := by omega
      have hl := ht k hk
      rw [he',neg_one_mul,neg_one_mul,neg_one_mul] at hl
      omega
    push Not at hneg
    exact le_trans (by decide : (-1 : ℤ) ≤ 0) (Finset.sum_nonneg hneg)
  · by_cases hpos : ∃ k ∈ orbit D j, 0 < P.pairing i k
    · obtain ⟨k,hk,hpos⟩ := hpos
      have he := fold_entry_bounds h D hne hs hk
      have he' : P.pairing i k = 1 := by omega
      have hu := ht k hk
      rw [he',one_mul,one_mul,one_mul] at hu
      omega
    push Not at hpos
    exact le_trans (Finset.sum_nonpos hpos) (by decide : (0 : ℤ) ≤ 1)

theorem fold_minor_bounds (h : TwistedType b e) (D : Diagram b) (i j : ι)
    (hne : orb D i ≠ orb D j) (hs : b.IsPos i ↔ b.IsPos j) :
    1 ≤ fold D i i * fold D j j - fold D i j * fold D j i ∧
      fold D i i * fold D j j - fold D i j * fold D j i ≤ 7 := by
  rw [fold_self h,fold_self h]
  obtain ⟨n,hn,hp,hcard⟩ := fold_period_exists h D
  have h1 := fold_bounds h D hne hs
  have h2 := fold_bounds h D hne.symm hs.symm
  have aux (x y : ℤ) (hx : -1 ≤ x ∧ x ≤ 1) (hy : -3 ≤ y ∧ y ≤ 3) :
      1 ≤ 2 * 2 - x * y ∧ 2 * 2 - x * y ≤ 7 := by
    have : x = -1 ∨ x = 0 ∨ x = 1 := by omega
    rcases this with rfl | rfl | rfl <;> omega
  have hi := hcard i
  have hj := hcard j
  rcases hi with hi | hi
  · rw [mul_comm (fold D i j)]
    exact aux _ _ (by omega) (by omega)
  rcases hj with hj | hj
  · exact aux _ _ (by omega) (by omega)
  exact aux _ _ (fold_full_bounds h D hn hp hi hj hne hs) (by omega)

end GI.Geck.Bruhat
