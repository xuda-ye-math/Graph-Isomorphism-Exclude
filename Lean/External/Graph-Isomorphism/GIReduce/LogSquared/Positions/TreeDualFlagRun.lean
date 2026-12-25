module

public import GIReduce.LogSquared.Positions.TreeDualFlagIndex

@[expose] public section

/-! # At most one split per dimension, with harmless padding -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis
open Module Function
open scoped _root_.Classical
namespace Flag
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
variable [Finite V]
namespace Index
variable (t : Index F V) (σ : G →* (V ≃ₗ[F] V)) (p : ℕ)
    [Fact p.Prime] [CharP F p]

def run : ℕ → Track σ p
  | 0 => beginAt σ p
  | n+1 => t.next (run n)

theorem progress (n : ℕ) :
    (t.run σ p n).A = ⊤ ∨ n ≤ finrank F (t.run σ p n).A := by
  let _ : Module.Finite F V := Module.Finite.of_finite
  induction n with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ n ih =>
    rw [run]
    let d := t.run σ p n
    by_cases h : d.A = ⊤
    · exact Or.inl (Track.persists d _ _ h)
    have lt := Submodule.finrank_lt_finrank_of_lt
      (Track.grows d (t.valid _ d.exists_accept)
        (t.valid (IsCompl (t.nextHead d)) (exists_isCompl _)) h)
    exact Or.inr (Nat.lt_of_le_of_lt (ih.resolve_left h) lt)

abbrev last := t.run σ p (finrank F V)

theorem complete : (t.last σ p).A = ⊤ := by
  let _ : Module.Finite F V := Module.Finite.of_finite
  rcases t.progress σ p (finrank F V) with h|h
  · exact h
  exact Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top]; exact h)

def result : Graded σ p where
  W := V
  τ := (t.last σ p).act
  decomposed := finish (t.last σ p).clear (t.complete σ p)
  dimension := rfl
  factors := (t.last σ p).factors
  primary := (t.last σ p).primary
end Index

end Flag
end GI.LogSquared.Positions.Mixed.Passive.DualAxis
end
