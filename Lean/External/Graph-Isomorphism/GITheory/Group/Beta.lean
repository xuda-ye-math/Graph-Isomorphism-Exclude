module

public import GITheory.Group.Composition

@[expose] public section

/-!
# Nonabelian mass of a chosen composition chain

The product takes one factor for each nonabelian simple quotient. The
subgroup and residual inequalities are uniform in the choice of chain.
-/

noncomputable section
namespace GI.CompositionChain

universe u

open scoped Classical in
def beta : {G : Type u} → [Group G] → CompositionChain G → ℕ
  | _, _, @trivial _ _ _ => 1
  | G, _, @step _ _ N _ _ rest =>
    if IsMulCommutative (G ⧸ N) then beta rest else beta rest * Nat.card (G ⧸ N)

variable {G : Type u} [Group G] [h : Finite G]

theorem beta_pos (c : CompositionChain G) : 0 < c.beta := by
  revert h
  induction c with
  | trivial => exact Nat.one_pos
  | step N rest ih =>
    intro hG
    rw [beta]
    have hp : 0 < rest.beta := ih
    split
    · exact hp
    · exact Nat.mul_pos hp Nat.card_pos

omit [Finite G] in
theorem beta_dvd (c : CompositionChain G) : c.beta ∣ Nat.card G := by
  induction c with
  | trivial => exact one_dvd _
  | @step H _ N hn hs rest ih =>
    have hb : rest.beta ∣ Nat.card N := ih
    rw [beta, ← N.card_mul_index, N.index_eq_card]
    split
    · exact dvd_mul_of_dvd_left hb _
    · exact Nat.mul_dvd_mul_right hb _

end GI.CompositionChain
