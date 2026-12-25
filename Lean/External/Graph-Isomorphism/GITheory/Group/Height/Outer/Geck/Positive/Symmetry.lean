module

public import GITheory.Group.Height.Outer.Geck.Positive.Pairing

@[expose] public section

/-!
# Orthogonality in diagram orbits

For an involution, the pairing of a root with its image is even.
For a symmetry of order three, a nonzero pairing forces either a
root of height zero or a pair of opposite roots with incompatible
heights.
-/

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} [Finite ι] [P.IsReduced]

theorem laced_pairing_reflect_right (h : SimplyLaced b) (i j k : ι) :
    P.pairing i (P.reflectionPerm k j) = P.pairing i j - P.pairing j k * P.pairing i k := by
  rw [laced_symmetric h i _, pairing_reflect, laced_symmetric h j i, laced_symmetric h k i]

theorem diagram_pairing_bounds (h : SimplyLaced b) (D : Diagram b) (i : ι)
    (hne : D.root i ≠ i) : -1 ≤ P.pairing i (D.root i) ∧ P.pairing i (D.root i) ≤ 1 := by
  apply laced_long h _ _ hne.symm
  intro he
  have he' := congrArg b.height he
  rw [root_reflect_height, P.pairing_same, diagram_height] at he'
  have := b.height_ne_zero i
  omega

theorem diagram_even (h : SimplyLaced b) (D : Diagram b)
    (hs : ∀ i : b.support, D.base i ≠ i → P.pairing i (D.base i) = 0)
    (ht : ∀ i, D.root (D.root i) = i) (i : ι) : Even (P.pairing i (D.root i)) := by
  have simple (j : b.support) : Even (P.pairing j (D.root j)) := by
    change Even (P.pairing j (D.base j))
    by_cases hj : D.base j = j
    · rw [hj, P.pairing_same]
      exact even_two
    · rw [hs j hj]
      exact Even.zero
  refine b.induction_reflect i (p := fun j => Even (P.pairing j (D.root j))) ?_
    (fun j hj => simple ⟨j, hj⟩) ?_
  · intro j hj
    rw [← D.reflect, P.pairing_reflectionPerm_self_left, P.pairing_reflectionPerm_self_right,
      neg_neg]
    exact hj
  · intro j k hj hk
    obtain ⟨x, hx⟩ := hj
    obtain ⟨y, hy⟩ := simple ⟨k, hk⟩
    change P.pairing k (D.root k) = y + y at hy
    have he : P.pairing k (D.root j) = P.pairing j (D.root k) := by
      rw [laced_symmetric h k _, ← D.pairing j (D.root k), ht]
    rw [← D.reflect, pairing_reflect, laced_pairing_reflect_right h, laced_pairing_reflect_right h,
      D.pairing, he, hx, hy]
    exact ⟨x - P.pairing j k * P.pairing j (D.root k) + (P.pairing j k)^2 * y, by ring⟩

theorem diagram_pairing_three (h : SimplyLaced b) (D : Diagram b)
    (ht : ∀ i, D.root (D.root (D.root i)) = i) (i : ι) (hne : D.root i ≠ i) :
    P.pairing i (D.root i) = 0 := by
  have hb := diagram_pairing_bounds h D i hne
  have hn := b.height_ne_zero i
  let k := P.reflectionPerm (D.root i) i
  have hk : b.height k = b.height i - P.pairing i (D.root i) * b.height i := by
    rw [root_reflect_height, diagram_height]
  have h1 : P.pairing i (D.root i) ≠ 1 := by
    intro he
    apply b.height_ne_zero k
    rw [hk, he, one_mul, sub_self]
  by_contra hz
  have he : P.pairing i (D.root i) = -1 := by omega
  rw [he, neg_one_mul] at hk
  have hd : b.height (D.root (D.root i)) = b.height i := by rw [diagram_height, diagram_height]
  have h2 : P.pairing i (D.root (D.root i)) = -1 := by
    rw [laced_symmetric h, ← D.pairing (D.root (D.root i)) i, ht, he]
  have h3 : P.pairing k (D.root (D.root i)) = -2 := by
    rw [pairing_reflect, h2, D.pairing, he]
    decide
  have h4 := laced_long h (D.root (D.root i)) k (by
    intro h'
    have := congrArg b.height h'
    omega) (by
      intro h'
      have hh := congrArg b.height h'
      rw [root_reflect_height b (D.root (D.root i)), P.pairing_same] at hh
      omega)
  omega

theorem diagram_pairing {e : ℕ} (h : TwistedType b e) (D : Diagram b) (i : ι)
    (hne : D.root i ≠ i) : P.pairing i (D.root i) = 0 := by
  have hl := h.vertex.1
  obtain ⟨hs, ht | ht⟩ := twisted_base_data h D
  · obtain ⟨z, hz⟩ := diagram_even hl D hs (diagram_order_two D ht) i
    have := diagram_pairing_bounds hl D i hne
    omega
  · exact diagram_pairing_three hl D (diagram_order_three D ht) i hne

end GI.Geck.Bruhat
