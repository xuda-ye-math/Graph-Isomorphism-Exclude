module

public import GIReduce.LogSquared.Tables.LeviCore

@[expose] public section

/-!
# Stopping with one final relative-index step

After fixing an auxiliary tuple we need only bound the index of the
remaining point stabilizer. It need not contain the entire tuple fixer.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Residual
open GI.Tables GI.LogSquared.Models GI.LogSquared.Classical.Twist.Data

variable {T X : Type} [Group T] [DecidableEq X] {n B E m : ℕ}
    (D : Listing T) (τ : RightAction T (Fin n)) (i : Fin n) (σ : RightAction T X)

def last (xs : List X) : Node T :=
  let S := fixed σ xs
  let U := Linear.point τ i
  ⟨S.group ⊓ U.group,fun g =>
    let := S.test
    let := U.test
    decidable_of_iff (g ∈ S.group ∧ g ∈ U.group) Iff.rfl⟩

theorem inside (xs : List X) : (last τ i σ xs).group ≤ (fixed σ xs).group := inf_le_left

structure Good (xs : List X) (B E : ℕ) : Prop where
  step : (last τ i σ xs).group.relIndex (fixed σ xs).group ≤ B
  leaves : (last τ i σ xs).group.index ≤ E

def test (B E : ℕ) (xs : List X) : Bool :=
  let s := ((fixed σ xs).points D).length
  let t := ((last τ i σ xs).points D).length
  decide (t ≤ B*s ∧ t ≤ E)

theorem test_iff (xs : List X) :
    test D τ i σ B E xs = true ↔ Good τ i σ xs B E := by
  have := D.finite
  simp only [test,decide_eq_true_eq,Node.count]
  have hs := Subgroup.relIndex_mul_index (inside τ i σ xs)
  constructor
  · intro h
    exact ⟨Nat.le_of_mul_le_mul_right (hs.le.trans h.1) Subgroup.index_pos,h.2⟩
  intro h
  exact ⟨hs.ge.trans (Nat.mul_le_mul_right _ h.step),h.leaves⟩

def finish [Finite X] (hw : Nat.card X ≤ B) (xs : List X) (h : Good τ i σ xs B E) :
    Refinement τ i B E :=
  ⟨last τ i σ xs,Star.extend D (inside τ i σ xs) h.step (fixChain D σ hw xs),
    inf_le_right,h.leaves⟩

end GI.LogSquared.Star.Residual
