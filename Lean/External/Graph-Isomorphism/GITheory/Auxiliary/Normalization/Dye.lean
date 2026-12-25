module

public import GITheory.Auxiliary.Normalization.Grid
public import GITheory.Vector.Selection.Large

@[expose] public section

/-!
# Index of a coloring stabilizer

The same action is used before the first call and for small blocks
inside a call. No group-order estimate is needed for this step.
-/

namespace GI.Auxiliary.Normalization

open Equiv

variable {G X : Type} [Group G]

def dye (π : G →* Perm X) (k : ℕ) : RightAction G (X → Fin k) where
  act c g x := c (π g x)
  act_one c := by ext x; simp
  act_mul c g h := by ext x; simp

theorem dye_index [Fintype X] (π : G →* Perm X) {s k : ℕ}
    (hk : k ≤ threshold s) (c : X → Fin k) :
    ((dye π k).stabilizer c).index ≤ 2^(bits s * Fintype.card X) := by
  refine (Selection.index_stabilizer _ _).trans ?_
  rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,pow_mul]
  exact Nat.pow_le_pow_left (hk.trans (threshold_le _)) _

theorem mem_dye (π : G →* Perm X) {k : ℕ} (c : X → Fin k) (g : G) :
    g ∈ (dye π k).stabilizer c ↔ ∀ x, c (π g x) = c x :=
  funext_iff

end GI.Auxiliary.Normalization
