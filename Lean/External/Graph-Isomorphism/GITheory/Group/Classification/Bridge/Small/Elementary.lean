module

public import GITheory.Group.Classification.Explicit

@[expose] public section

/-!
# The cyclic and alternating alternatives of the external catalog

The cyclic case is incompatible with nontrivial perfectness. The local
natural alternating model begins at degree seven. The two smaller
degrees in the external statement have orders at most 360, so they fit
the small-order branch of the local exceptional alternative.
-/

namespace GI.Simple.SmallBridge

variable {T : Type*} [Group T]

theorem no_cyclic [Nontrivial T] [Group.IsPerfect T] :
    ¬ ∃ p : ℕ, p.Prime ∧ Nonempty (T ≃* Multiplicative (ZMod p)) := by
  rintro ⟨p,_,⟨e⟩⟩
  have hc : IsMulCommutative T := isMulCommutative_iff.mpr fun x y =>
    e.injective (by rw [map_mul,map_mul,mul_comm])
  exact top_ne_bot (Group.IsPerfect.commutator_eq_top.symm.trans
    ((commutator_eq_bot_iff T).mpr hc))

theorem alternating (h : ∃ n : ℕ, 5 ≤ n ∧ Nonempty (T ≃* alternatingGroup (Fin n))) :
    NaturalAlternating T ∨ Nat.card T ≤ 360 := by
  obtain ⟨n,hn,⟨e⟩⟩ := h
  by_cases hg : 7 ≤ n
  · exact Or.inl ⟨n,hg,⟨e⟩⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  right
  rw [Nat.card_congr e.toEquiv,nat_card_alternatingGroup,Nat.card_fin]
  exact (Nat.div_le_div_right (Nat.factorial_le (show n ≤ 6 by omega))).trans (by decide)

theorem of_alternating (h : ∃ n : ℕ, 5 ≤ n ∧ Nonempty (T ≃* alternatingGroup (Fin n))) :
    NaturalAlternating T ∨ ClassicalFamily T ∨ ExceptionalModel T := by
  rcases alternating h with ha|hs
  · exact Or.inl ha
  exact Or.inr (Or.inr (Or.inl (hs.trans (by decide))))

/-- Eliminate the first two disjuncts while leaving the rest of the
catalog to its own model-specific proof. -/
theorem dispatch [Nontrivial T] [Group.IsPerfect T] {P : Prop}
    (h : (∃ p : ℕ, p.Prime ∧ Nonempty (T ≃* Multiplicative (ZMod p))) ∨
      (∃ n : ℕ, 5 ≤ n ∧ Nonempty (T ≃* alternatingGroup (Fin n))) ∨ P)
    (hp : P → NaturalAlternating T ∨ ClassicalFamily T ∨ ExceptionalModel T) :
    NaturalAlternating T ∨ ClassicalFamily T ∨ ExceptionalModel T :=
  (h.resolve_left no_cyclic).elim of_alternating hp

end GI.Simple.SmallBridge
