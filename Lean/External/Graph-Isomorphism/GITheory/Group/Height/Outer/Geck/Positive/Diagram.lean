module

public import GITheory.Group.Height.Outer.Geck.Positive.Symmetry

@[expose] public section

/-!
# Strong orthogonality of twisted diagram orbits

Distinct orbit mates have zero pairing. No combination with two nonzero
integral coefficients is a root, including sums and differences.
-/

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} {e : ℕ} [Finite ι] [P.IsReduced]

theorem orbit_pairing (h : TwistedType b e) (D : Diagram b) (i : ι) (n : ℕ)
    (hne : (D.root ^ n) i ≠ i) : P.pairing i ((D.root ^ n) i) = 0 := by
  rw [← diagramPower_root] at hne ⊢
  exact diagram_pairing h _ _ hne

theorem orbit_pairing_pair (h : TwistedType b e) (D : Diagram b) (i : ι) (m n : ℕ)
    (hne : (D.root ^ m) i ≠ (D.root ^ n) i) :
    P.pairing ((D.root ^ m) i) ((D.root ^ n) i) = 0 := by
  rcases le_total m n with hm | hn
  · rw [← Nat.sub_add_cancel hm, pow_add, Equiv.Perm.mul_apply] at hne ⊢
    exact orbit_pairing h D _ _ hne.symm
  · rw [← Nat.sub_add_cancel hn, pow_add, Equiv.Perm.mul_apply] at hne ⊢
    rw [laced_symmetric h.vertex.1]
    exact orbit_pairing h D _ _ hne

theorem orthogonal_not_mixed (h : SimplyLaced b) {i k : ι} (hp : P.pairing i k = 0)
    (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0) (j : ι) :
    P.root j ≠ m • P.root i + n • P.root k := by
  intro he
  have hi := congrArg (P.coroot' i) he
  have hk := congrArg (P.coroot' k) he
  have hp' : P.pairing k i = 0 := (laced_symmetric h k i).trans hp
  simp only [map_add, map_smul, P.root_coroot'_eq_pairing, smul_eq_mul, P.pairing_same,
    hp, hp', mul_zero, add_zero, zero_add] at hi hk
  have h1 : j ≠ i := by
    rintro rfl
    omega
  have h2 : j ≠ P.reflectionPerm i i := by
    intro hj
    rw [hj, P.pairing_reflectionPerm_self_left, hp] at hk
    omega
  have := laced_long h i j h1 h2
  omega

theorem orbit_not_mixed (h : TwistedType b e) (D : Diagram b) (i : ι) (t : ℕ)
    (hne : (D.root ^ t) i ≠ i) (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0) (j : ι) :
    P.root j ≠ m • P.root i + n • P.root ((D.root ^ t) i) :=
  orthogonal_not_mixed h.vertex.1 (orbit_pairing h D i t hne) m n hm hn j

theorem orbit_not_sum (h : TwistedType b e) (D : Diagram b) (i : ι) (t : ℕ)
    (hne : (D.root ^ t) i ≠ i) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (j : ι) :
    P.root j ≠ m • P.root i + n • P.root ((D.root ^ t) i) := by
  simpa using orbit_not_mixed h D i t hne m n (by omega) (by omega) j

theorem orbit_not_sub (h : TwistedType b e) (D : Diagram b) (i : ι) (t : ℕ)
    (hne : (D.root ^ t) i ≠ i) (j : ι) : P.root j ≠ P.root i - P.root ((D.root ^ t) i) := by
  simpa [sub_eq_add_neg] using orbit_not_mixed h D i t hne 1 (-1) (by decide) (by decide) j

end GI.Geck.Bruhat
