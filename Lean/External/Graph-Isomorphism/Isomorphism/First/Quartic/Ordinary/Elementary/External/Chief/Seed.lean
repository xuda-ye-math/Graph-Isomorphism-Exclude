module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Levels

@[expose] public section

/-!
# The seed of a perfect link survives the head refinement
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d}

open scoped Elementary

private theorem trivial_seed {B : N.NormalNode} (k : ℕ) (e : Elementary N B)
    (hc : Nat.card e.upper.group ≤ 2^k) : (shrink k e hc).link.seed = 1 := by
  induction k generalizing e with
  | zero =>
    have : Nontrivial e.upper.group := e.upper.group.nontrivial_iff_ne_bot.mpr
      (bot_lt_iff_ne_bot.mp (bot_le.trans_lt e.strict))
    exact False.elim (Finite.one_lt_card.not_ge hc)
  | succ k ih =>
    rw [shrink]
    dsimp only
    split
    · rfl
    · apply ih

def perfectHead (B U : N.NormalNode) :=
  U.group ≤ (B.derivedOver N.domain U N.gens N.generated).group

open scoped Classical in
theorem seed_test (B : N.NormalNode) (u : B.Head) :
    (refineHead N B u).link.seed =
      if perfectHead B u.upper then u.seed else 1 := by
  unfold refineHead
  dsimp only
  let := u.upper.included N.domain (B.derivedOver N.domain u.upper N.gens N.generated)
  by_cases hp : perfectHead B u.upper
  · rw [ite_eq_left hp]
    unfold perfectHead at hp
    rw [dite_eq_left hp]
  · rw [ite_eq_right hp]
    unfold perfectHead at hp
    rw [dite_eq_right hp]
    apply trivial_seed


end GI.Vector.Affine.Frame.Chief
