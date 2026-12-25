module

public import GITheory.Group.Semisimple.Primitive
public import GITheory.Group.Simple.Alternating.Outer

@[expose] public section

/-!
# Eliminating alternating and bounded-order simple groups

The residual inequality need only be established for large simple
groups outside the natural alternating family. It suffices to bound
solvable subgroups of the outer group polynomially in the faithful
permutation degree, or polynomially in the logarithm of the order.
The cutoff can be any fixed power of two.
-/

namespace GI

universe u

variable {T : Type*} [Group T] [Finite T] {d : ℕ}

omit [Finite T] in
theorem EmbedsSym.card (h : EmbedsSym d T) : Nat.card T ≤ d.factorial := by
  obtain ⟨f,hi⟩ := h
  have ht := Nat.card_le_card_of_injective _ hi
  rwa [Nat.card_perm,Nat.card_fin] at ht

theorem EmbedsSym.two_le [Nontrivial T] (h : EmbedsSym d T) : 2 ≤ d := by
  have ht : 1 < d.factorial := Finite.one_lt_card.trans_le h.card
  by_contra! hn
  interval_cases d <;> simp at ht

omit [Finite T] in
theorem EmbedsSym.order_log (h : EmbedsSym d T) : Nat.log 2 (Nat.card T) ≤ d^2 := by
  have hd : d ≤ 2^d := (Nat.lt_pow_self (by decide)).le
  have hn := h.card.trans ((Nat.factorial_le_pow d).trans (Nat.pow_le_pow_left hd d))
  rw [← pow_mul,← pow_two] at hn
  exact (Nat.log_mono_right hn).trans (Nat.log_pow (by decide : 1 < 2) _).le

namespace Simple

theorem outerMax_alternating (h : NaturalAlternating T) : outerMax T ≤ 2 := by
  obtain ⟨n,hn,⟨e⟩⟩ := h
  exact (outerMax_order T).trans ((Nat.card_congr (outerCongr e).toEquiv).trans
    (alternating_outer_card (by rwa [Nat.card_fin]))).le

theorem outerMax_bounded {k : ℕ} (hk : Nat.card T ≤ 2^k) :
    outerMax T ≤ 2^(k^2) := by
  have ht := Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective (inner T))
  have hl := Nat.log_mono_right (b := 2) hk
  rw [Nat.log_pow (by decide)] at hl
  exact (outerMax_order T).trans (ht.trans ((automorphism_count T).trans (by
    rw [pow_two,pow_mul]
    exact (Nat.pow_le_pow_left hk _).trans (Nat.pow_le_pow_right (by positivity) hl))))

theorem OuterDegree.of_remaining {k a : ℕ}
    (h : ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
      ¬ NaturalAlternating T → 2^k < Nat.card T →
      ∀ d, EmbedsSym d T → ∀ L : Subgroup (Outer T), Group.IsSolvable L → Nat.card L ≤ d^a) :
    OuterDegree.{u} (2 + max 1 (max (k^2) a)) := by
  intro T _ _ _ _ d hd
  have h2 := hd.two_le
  have hpos : 0 < d := by omega
  rw [pow_add]
  apply Nat.mul_le_mul (Nat.pow_le_pow_left h2 2)
  by_cases ha : NaturalAlternating T
  · exact (outerMax_alternating ha).trans (h2.trans (Nat.le_self_pow (by omega) _))
  by_cases hk : Nat.card T ≤ 2^k
  · exact (outerMax_bounded hk).trans ((Nat.pow_le_pow_left h2 _).trans
      (Nat.pow_le_pow_right hpos (by omega)))
  exact (outerMax_le (h T ha (lt_of_not_ge hk) d hd)).trans
    (Nat.pow_le_pow_right hpos (by omega))

theorem OuterDegree.of_log {k a : ℕ}
    (h : ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
      ¬ NaturalAlternating T → 2^k < Nat.card T →
      ∀ L : Subgroup (Outer T), Group.IsSolvable L → Nat.card L ≤ (Nat.log 2 (Nat.card T))^a) :
    OuterDegree.{u} (2 + max 1 (max (k^2) (2*a))) := by
  apply OuterDegree.of_remaining
  intro T _ _ _ _ ht hk d hd L hl
  rw [pow_mul]
  exact (h T ht hk L hl).trans (Nat.pow_le_pow_left hd.order_log a)

end Simple
end GI
