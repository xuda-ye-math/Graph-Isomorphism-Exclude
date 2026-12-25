module

public import GITheory.Group.Height.Proper.Classical
public import GITheory.Group.Height.Proper.Diagram
public import GITheory.Group.Height.Proper.Split

@[expose] public section

/-!
# A uniform automorphism exponent within the task budget

The exponent is controlled by the fixed points of the diagram-field
twists. There is no additional assumption on automorphism orders.
The natural alternating groups have a separate exact outer bound.
-/

namespace GI.Simple

variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T]

theorem ExceptionalModel.generators (h : ExceptionalModel T) :
    ∃ xs : List T, listGroup xs = ⊤ ∧ xs.length ≤ 20282 := by
  rcases h with h|h|h|h|h|h
  · obtain ⟨xs,hg,hl⟩ := log_generators h
    exact ⟨xs,hg,by omega⟩
  · obtain ⟨xs,hg,hl⟩ := h.bounded.generators
    exact ⟨xs,hg,by omega⟩
  · obtain ⟨xs,hg,hl⟩ := h.bounded.generators
    exact ⟨xs,hg,by omega⟩
  · obtain ⟨xs,hg,hl⟩ := h.bounded.generators
    exact ⟨xs,hg,by omega⟩
  · obtain ⟨xs,hg,hl⟩ := h.generators
    exact ⟨xs,hg,by omega⟩
  exact h.generators

theorem ExceptionalModel.aut_power (h : ExceptionalModel T) :
    Nat.card (MulAut T) ≤ Nat.card T ^ 20282 := by
  obtain ⟨xs,hg,hb⟩ := h.generators
  exact aut_generators xs hg hb

omit [IsSimpleGroup T] in
private theorem extend_power {m n : ℕ} (h : Nat.card (MulAut T) ≤ Nat.card T ^ m)
    (hn : m ≤ n) : Nat.card (MulAut T) ≤ Nat.card T ^ n :=
  h.trans (Nat.pow_le_pow_right Nat.card_pos hn)

variable [Group.IsPerfect T]

theorem ExplicitClassification.aut_power (main : ExplicitClassification.{0})
    (ha : ¬ NaturalAlternating T) :
    Nat.card (MulAut T) ≤ Nat.card T ^ 20282 := by
  rcases main T with h|hc|he
  · exact (ha h).elim
  · exact extend_power hc.aut_power (by decide : 2+2*128 ≤ 20282)
  exact he.aut_power

end GI.Simple
